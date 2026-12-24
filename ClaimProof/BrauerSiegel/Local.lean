module

/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
public import ClaimProof.BrauerSiegel.Defs

@[expose] public section

/-!
# Local constraints on the invariants of an asymptotically exact family

Tsfasman–Vlăduţ §2: for a rational prime `p` and a number field `K`,
`∑_m m · N_{p^m}(K) ≤ [K:ℚ]`; passing to the limit gives the constraints `LocalConstraints`
on the invariants `φ` of an asymptotically exact family.
-/

noncomputable section
open NumberField Filter Topology

namespace BrauerSiegel

open IsDedekindDomain

section
variable (K : Type) [Field K] [NumberField K]

/-- The norm of a prime ideal of `𝓞 K` is a prime power. -/
theorem isPrimePow_absNorm (P : HeightOneSpectrum (𝓞 K)) :
    IsPrimePow (Ideal.absNorm P.asIdeal) := by
  have : P.asIdeal.IsMaximal := P.isMaximal
  obtain ⟨p, n, hn, -, hp, h⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal
  rw [h]
  exact hp.isPrimePow.pow hn.ne'

theorem primeCount_eq_zero_of_not_isPrimePow {q : ℕ} (hq : ¬ IsPrimePow q) :
    primeCount K q = 0 := by
  unfold primeCount
  have : IsEmpty {P : HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q} :=
    ⟨fun P => hq (P.2 ▸ isPrimePow_absNorm K P.1)⟩
  exact Nat.card_of_isEmpty

variable {K}

/-- A prime of `𝓞 K` of norm `p ^ n` lies over `(p)`. -/
theorem liesOver_of_absNorm_eq_pow {p : ℕ} (hp : p.Prime) {n : ℕ} (P : HeightOneSpectrum (𝓞 K))
    (h : Ideal.absNorm P.asIdeal = p ^ n) :
    P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have : Fact p.Prime := ⟨hp⟩
  have : P.asIdeal.IsPrime := P.isPrime
  have hmem : ((p : ℕ) : 𝓞 K) ∈ P.asIdeal := by
    have h1 : ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 K) ∈ P.asIdeal := Ideal.absNorm_mem _
    rw [h, Nat.cast_pow] at h1
    exact P.isPrime.mem_of_pow_mem n h1
  have hle : Ideal.span {(p : ℤ)} ≤ P.asIdeal.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ P.asIdeal
    simpa using hmem
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hne : P.asIdeal.under ℤ ≠ ⊤ := (Ideal.IsPrime.under ℤ P.asIdeal).ne_top
  exact ⟨hmax.eq_of_le hne hle⟩

/-- A prime of `𝓞 K` of norm `p ^ n` has inertia degree `n` over `ℤ`. -/
theorem inertiaDeg_of_absNorm_eq_pow {p : ℕ} (hp : p.Prime) {n : ℕ} (P : HeightOneSpectrum (𝓞 K))
    (h : Ideal.absNorm P.asIdeal = p ^ n) : P.asIdeal.inertiaDeg ℤ = n := by
  have : P.asIdeal.IsPrime := P.isPrime
  have := liesOver_of_absNorm_eq_pow hp P h
  have h1 := Ideal.pow_inertiaDeg p P.asIdeal
  rw [h] at h1
  exact Nat.pow_right_injective hp.two_le h1

theorem sum_ite_eq_succ_le (n M : ℕ) :
    ∑ m ∈ Finset.range M, (if n = m + 1 then n else 0) ≤ n := by
  calc ∑ m ∈ Finset.range M, (if n = m + 1 then n else 0)
      ≤ ∑ m ∈ Finset.range M, (if m = n - 1 then n else 0) := by
        refine Finset.sum_le_sum fun m _ => ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · omega
        · exact Nat.zero_le _
        · exact le_rfl
    _ ≤ n := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _

variable (K)

/-- Tsfasman–Vlăduţ §2: `∑_{m ≥ 1} m · N_{p^m}(K) ≤ [K:ℚ]` (all finite partial sums). -/
theorem sum_mul_primeCount_pow_le {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ m ∈ Finset.range M, (m + 1) * primeCount K (p ^ (m + 1)) ≤ Module.finrank ℚ K := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [RingOfIntegers.rank] at hsum
  have hcard : ∀ m : ℕ, primeCount K (p ^ (m + 1)) ≤
      (Finset.univ.filter (fun Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
        Q.1.inertiaDeg ℤ = m + 1)).card := by
    intro m
    unfold primeCount
    let f : {P : HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = p ^ (m + 1)} →
        {Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) // Q.1.inertiaDeg ℤ = m + 1} := fun P =>
      ⟨⟨P.1.asIdeal, P.1.isPrime, liesOver_of_absNorm_eq_pow hp P.1 P.2⟩,
        inertiaDeg_of_absNorm_eq_pow hp P.1 P.2⟩
    have hf : Function.Injective f := by
      intro P Q h
      have h2 : P.1.asIdeal = Q.1.asIdeal := congrArg (fun x => x.1.1) h
      exact Subtype.ext (HeightOneSpectrum.ext h2)
    have h1 := Nat.card_le_card_of_injective f hf
    have h2 : Nat.card {Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) // Q.1.inertiaDeg ℤ = m + 1} =
        (Finset.univ.filter (fun Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
          Q.1.inertiaDeg ℤ = m + 1)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h1.trans h2.le
  calc ∑ m ∈ Finset.range M, (m + 1) * primeCount K (p ^ (m + 1))
      ≤ ∑ m ∈ Finset.range M, ∑ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          (if Q.1.inertiaDeg ℤ = m + 1 then Q.1.inertiaDeg ℤ else 0) := by
        refine Finset.sum_le_sum fun m _ => ?_
        refine (Nat.mul_le_mul_left _ (hcard m)).trans (le_of_eq ?_)
        rw [Finset.card_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ => ?_
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    _ = ∑ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), ∑ m ∈ Finset.range M,
          (if Q.1.inertiaDeg ℤ = m + 1 then Q.1.inertiaDeg ℤ else 0) := Finset.sum_comm
    _ ≤ ∑ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), Q.1.inertiaDeg ℤ :=
        Finset.sum_le_sum fun Q _ => sum_ite_eq_succ_le _ M
    _ ≤ ∑ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := by
        refine Finset.sum_le_sum fun Q _ => ?_
        have : Q.1.IsPrime := Q.2.1
        exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos ℤ Q.1)
    _ = Module.finrank ℚ K := hsum

theorem primeCount_le_finrank' (q : ℕ) : primeCount K q ≤ Module.finrank ℚ K := by
  by_cases hq : IsPrimePow q
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h := sum_mul_primeCount_pow_le K hp (m + 1)
    rw [Finset.sum_range_succ] at h
    calc primeCount K (p ^ (m + 1)) ≤ (m + 1) * primeCount K (p ^ (m + 1)) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      _ ≤ _ := Nat.le_add_left _ _
      _ ≤ _ := h
  · rw [primeCount_eq_zero_of_not_isPrimePow K hq]
    exact Nat.zero_le _

end

section family
variable {K : ℕ → Type} [∀ j, Field (K j)] [∀ j, NumberField (K j)]

theorem localConstraints {φR φC : ℝ} {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K φR φC φ) :
    LocalConstraints φR φC φ where
  phiR_nonneg := ge_of_tendsto' h.real fun j => div_nonneg (Nat.cast_nonneg _) (genus_nonneg _)
  phiC_nonneg := ge_of_tendsto' h.complex fun j => div_nonneg (Nat.cast_nonneg _) (genus_nonneg _)
  phi_nonneg q :=
    ge_of_tendsto' (h.prime q) fun j => div_nonneg (Nat.cast_nonneg _) (genus_nonneg _)
  phi_eq_zero q hq := by
    have h1 := h.prime q
    have h2 : (fun j => (primeCount (K j) q : ℝ) / genus (K j)) = fun _ => (0 : ℝ) := by
      funext j
      rw [primeCount_eq_zero_of_not_isPrimePow _ hq, Nat.cast_zero, zero_div]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  sum_le p hp M := by
    have hL : Tendsto (fun j => ∑ m ∈ Finset.range M,
        ((m : ℝ) + 1) * ((primeCount (K j) (p ^ (m + 1)) : ℝ) / genus (K j))) atTop
        (𝓝 (∑ m ∈ Finset.range M, ((m : ℝ) + 1) * φ (p ^ (m + 1)))) :=
      tendsto_finsetSum _ fun m _ => (h.prime _).const_mul _
    have hR : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) / genus (K j)
        + 2 * ((InfinitePlace.nrComplexPlaces (K j) : ℝ) / genus (K j))) atTop
        (𝓝 (φR + 2 * φC)) := h.real.add (h.complex.const_mul 2)
    refine le_of_tendsto_of_tendsto' hL hR fun j => ?_
    have hg := genus_nonneg (K j)
    have h1 : ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * (primeCount (K j) (p ^ (m + 1)) : ℝ)
        ≤ (Module.finrank ℚ (K j) : ℝ) := by
      exact_mod_cast sum_mul_primeCount_pow_le (K j) hp M
    have h2 : (Module.finrank ℚ (K j) : ℝ) = (InfinitePlace.nrRealPlaces (K j) : ℝ)
        + 2 * (InfinitePlace.nrComplexPlaces (K j) : ℝ) := by
      exact_mod_cast (InfinitePlace.card_add_two_mul_card_eq_rank (K j)).symm
    calc ∑ m ∈ Finset.range M,
          ((m : ℝ) + 1) * ((primeCount (K j) (p ^ (m + 1)) : ℝ) / genus (K j))
        = (∑ m ∈ Finset.range M, ((m : ℝ) + 1) * (primeCount (K j) (p ^ (m + 1)) : ℝ))
            / genus (K j) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun m _ => (mul_div_assoc _ _ _).symm
      _ ≤ ((InfinitePlace.nrRealPlaces (K j) : ℝ)
            + 2 * (InfinitePlace.nrComplexPlaces (K j) : ℝ)) / genus (K j) :=
          div_le_div_of_nonneg_right (h1.trans h2.le) hg
      _ = _ := by ring

theorem isAsymptoticallyExact_of_degree_small
    (hg : Tendsto (fun j => genus (K j)) atTop atTop)
    (hn : Tendsto (fun j => (Module.finrank ℚ (K j) : ℝ) / genus (K j)) atTop (𝓝 0)) :
    IsAsymptoticallyExact K 0 0 (fun _ => 0) where
  genus_tendsto := hg
  real := by
    refine squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (genus_nonneg _)) (fun j => ?_) hn
    refine div_le_div_of_nonneg_right ?_ (genus_nonneg _)
    have := InfinitePlace.card_add_two_mul_card_eq_rank (K j)
    exact_mod_cast (by omega : InfinitePlace.nrRealPlaces (K j) ≤ Module.finrank ℚ (K j))
  complex := by
    refine squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (genus_nonneg _)) (fun j => ?_) hn
    refine div_le_div_of_nonneg_right ?_ (genus_nonneg _)
    have := InfinitePlace.card_add_two_mul_card_eq_rank (K j)
    exact_mod_cast (by omega : InfinitePlace.nrComplexPlaces (K j) ≤ Module.finrank ℚ (K j))
  prime q := by
    refine squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (genus_nonneg _)) (fun j => ?_) hn
    refine div_le_div_of_nonneg_right ?_ (genus_nonneg _)
    exact_mod_cast primeCount_le_finrank' (K j) q

theorem phi_eq_zero_of_bad {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K 0 0 φ) (q : ℕ) :
    φ q = 0 := by
  have hc := localConstraints h
  by_cases hq : IsPrimePow q
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h1 := hc.sum_le p hp (m + 1)
    rw [Finset.sum_range_succ] at h1
    have h2 : 0 ≤ ∑ x ∈ Finset.range m, ((x : ℝ) + 1) * φ (p ^ (x + 1)) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (hc.phi_nonneg _)
    have h3 := hc.phi_nonneg (p ^ (m + 1))
    have h4 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h5 : ((m : ℝ) + 1) * φ (p ^ (m + 1)) ≤ 0 := by linarith
    have h6 : φ (p ^ (m + 1)) ≤ 0 := by
      by_contra hcon
      have := mul_pos h4 (not_le.mp hcon)
      linarith
    exact le_antisymm h6 h3
  · exact hc.phi_eq_zero q hq

end family

end BrauerSiegel
