module

/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
public import ClaimProof.BrauerSiegel.Defs

@[expose] public section

/-!
# The limit of `log ζ_K(σ) / g_K` along an asymptotically exact family

For real `σ > 1`: `log ζ_K(σ) = Σ_q N_q(K) · lf q σ` (regrouping the prime sum by the norm), and
along an asymptotically exact family `log ζ_{K_j}(σ) / g_j → Σ_q φ_q · lf q σ` (Tannery).
-/

noncomputable section
open NumberField Filter Topology

namespace BrauerSiegel

/-! ### The number of primes of a given norm -/

section
variable (K : Type) [Field K] [NumberField K]

/-- A prime of norm `q` lies over the rational prime `q.minFac`. -/
theorem under_eq_span_minFac (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {q : ℕ}
    (h : Ideal.absNorm P.asIdeal = q) :
    P.asIdeal.under ℤ = Ideal.span {(q.minFac : ℤ)} := by
  have : P.asIdeal.IsPrime := P.isPrime
  have : NeZero P.asIdeal := ⟨P.ne_bot⟩
  have hp := Nat.absNorm_under_prime P.asIdeal
  have : P.asIdeal.LiesOver (P.asIdeal.under ℤ) := ⟨rfl⟩
  have hpow := Ideal.absNorm_pow_inertiaDeg (P.asIdeal.under ℤ) P.asIdeal
  have hmin : q.minFac = Ideal.absNorm (P.asIdeal.under ℤ) := by
    rw [← h, ← hpow, hp.pow_minFac (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne']
  rw [hmin]
  exact (Int.ideal_span_absNorm_eq_self _).symm

instance finite_primes_absNorm_eq (q : ℕ) :
    Finite {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q} := by
  have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = q} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) q).to_subtype
  refine Finite.of_injective
    (fun P : {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q} =>
      (⟨P.1.asIdeal, P.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = q})) ?_
  intro P Q hPQ
  exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val hPQ))

/-- `N_q(K) ≤ [K : ℚ]`: at most `[K : ℚ]` primes of `K` have a given norm. -/
theorem primeCount_le_finrank (K : Type) [Field K] [NumberField K] (q : ℕ) :
    primeCount K q ≤ Module.finrank ℚ K := by
  classical
  unfold primeCount
  by_cases hne : Nonempty
      {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q}
  swap
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  obtain ⟨⟨P0, hP0⟩⟩ := hne
  have : P0.asIdeal.IsMaximal := P0.isMaximal
  let p : Ideal ℤ := P0.asIdeal.under ℤ
  have hpmax : p.IsMaximal := Ideal.IsMaximal.under ℤ P0.asIdeal
  have hpprime : p.IsPrime := hpmax.isPrime
  have key : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm P.asIdeal = q →
      p = P.asIdeal.under ℤ := fun P hP => by
    show P0.asIdeal.under ℤ = P.asIdeal.under ℤ
    rw [under_eq_span_minFac K P0 hP0, under_eq_span_minFac K P hP]
  let f : {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q} →
      p.primesOver (𝓞 K) := fun P => ⟨P.1.asIdeal, P.1.isPrime, ⟨key P.1 P.2⟩⟩
  have hf : Function.Injective f := by
    intro P Q h
    have h2 : P.1.asIdeal = Q.1.asIdeal := congrArg Subtype.val h
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h2)
  have h1 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := p.primesOver (𝓞 K))] at h1
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
  rw [RingOfIntegers.rank K] at hsum
  have h2 : Fintype.card (p.primesOver (𝓞 K)) ≤
      ∑ Q : p.primesOver (𝓞 K), Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun Q _ => ?_
    have : Q.1.IsPrime := Q.2.1
    exact Nat.mul_pos (Ideal.ramificationIdx_pos ℤ Q.1) (Ideal.inertiaDeg_pos Q.1 ℤ)
  exact h1.trans (h2.trans hsum.le)

end

/-! ### The local factor -/

theorem lf_nonneg (q : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 ≤ lf q σ := by
  unfold lf
  rw [neg_nonneg]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 : (q : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have h3 : 0 < (q : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by linarith) _
    exact Real.log_nonpos (by linarith) (by linarith)

theorem lf_zero {σ : ℝ} (hσ : 0 < σ) : lf 0 σ = 0 := by
  simp [lf, Real.zero_rpow (by linarith : -σ ≠ 0)]

theorem lf_at_one (σ : ℝ) : lf 1 σ = 0 := by
  simp [lf]

theorem lf_le_two_mul_rpow (q : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) : lf q σ ≤ 2 * (q : ℝ) ^ (-σ) := by
  rcases lt_or_ge q 2 with hq | hq
  · interval_cases q
    · rw [lf_zero (by linarith)]
      simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    · rw [lf_at_one]
      simp
  · exact CMClassNumber.PrimeSumsA.neg_log_one_sub_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (CMClassNumber.PrimeSumsA.rpow_neg_le_half (by exact_mod_cast hq) hσ)

theorem summable_lf {σ : ℝ} (hσ : 1 < σ) : Summable (fun q : ℕ => lf q σ) :=
  Summable.of_nonneg_of_le (fun q => lf_nonneg q (by linarith))
    (fun q => lf_le_two_mul_rpow q hσ.le)
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left 2)

/-! ### `log ζ_K(σ)` as a sum over the norms -/

/-- `log ζ_K(σ) = Σ_q N_q(K) · (-log(1 - q^{-σ}))` for real `σ > 1`. -/
theorem hasSum_primeCount_lf (K : Type) [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun q : ℕ => (primeCount K q : ℝ) * lf q σ) (Real.log (CMClassNumber.zetaR K σ)) := by
  classical
  have h := CMClassNumber.PrimeSumsA.hasSum_log_zetaR K hσ
  let e := Equiv.sigmaFiberEquiv
    (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => Ideal.absNorm P.asIdeal)
  have h2 := e.hasSum_iff.mpr h
  refine h2.sigma (fun q => ?_)
  have hfin := finite_primes_absNorm_eq K q
  have := Fintype.ofFinite
    {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q}
  have h3 := hasSum_fintype
    (fun _ : {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q} =>
      lf q σ)
  convert h3 using 1
  · funext c
    simp only [Function.comp_apply, e, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, lf, c.2]
  · simp [primeCount, Nat.card_eq_fintype_card]

/-! ### The limit along an asymptotically exact family -/

theorem tendsto_log_zetaR_div_genus {K : ℕ → Type} [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    {φR φC : ℝ} {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K φR φC φ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun q : ℕ => φ q * lf q σ) ∧
    Tendsto (fun j => Real.log (CMClassNumber.zetaR (K j) σ) / genus (K j)) atTop
      (𝓝 (∑' q : ℕ, φ q * lf q σ)) := by
  have hrank : Tendsto (fun j => (Module.finrank ℚ (K j) : ℝ) / genus (K j)) atTop
      (𝓝 (φR + 2 * φC)) := by
    refine (h.real.add (h.complex.const_mul 2)).congr (fun j => ?_)
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank (K j)]
    push_cast
    ring
  have hev : ∀ᶠ j in atTop, 0 < genus (K j) ∧
      (Module.finrank ℚ (K j) : ℝ) / genus (K j) ≤ φR + 2 * φC + 1 :=
    (h.genus_tendsto.eventually_gt_atTop 0).and (hrank.eventually_le_const (by linarith))
  have hbd : ∀ᶠ j in atTop, ∀ q : ℕ, 0 ≤ (primeCount (K j) q : ℝ) / genus (K j) ∧
      (primeCount (K j) q : ℝ) / genus (K j) ≤ φR + 2 * φC + 1 := by
    filter_upwards [hev] with j hj q
    obtain ⟨hg, hC⟩ := hj
    refine ⟨div_nonneg (Nat.cast_nonneg _) hg.le, le_trans ?_ hC⟩
    have hle : (primeCount (K j) q : ℝ) ≤ (Module.finrank ℚ (K j) : ℝ) := by
      exact_mod_cast primeCount_le_finrank (K j) q
    exact div_le_div_of_nonneg_right hle hg.le
  have hφ0 : ∀ q, 0 ≤ φ q := fun q =>
    ge_of_tendsto (h.prime q) (hbd.mono fun j hj => (hj q).1)
  have hφC : ∀ q, φ q ≤ φR + 2 * φC + 1 := fun q =>
    le_of_tendsto (h.prime q) (hbd.mono fun j hj => (hj q).2)
  have hlf : ∀ q : ℕ, 0 ≤ lf q σ := fun q => lf_nonneg q (by linarith)
  have hsumC : Summable (fun q : ℕ => (φR + 2 * φC + 1) * lf q σ) := (summable_lf hσ).mul_left _
  have hsum : Summable (fun q : ℕ => φ q * lf q σ) :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (hφ0 q) (hlf q))
      (fun q => mul_le_mul_of_nonneg_right (hφC q) (hlf q)) hsumC
  refine ⟨hsum, ?_⟩
  have hT := tendsto_tsum_of_dominated_convergence
    (f := fun j q => (primeCount (K j) q : ℝ) / genus (K j) * lf q σ)
    (g := fun q => φ q * lf q σ) (bound := fun q => (φR + 2 * φC + 1) * lf q σ) hsumC
    (fun q => (h.prime q).mul_const _)
    (by
      filter_upwards [hbd] with j hj q
      rw [Real.norm_of_nonneg (mul_nonneg (hj q).1 (hlf q))]
      exact mul_le_mul_of_nonneg_right (hj q).2 (hlf q))
  refine hT.congr (fun j => ?_)
  rw [← (hasSum_primeCount_lf (K j) hσ).tsum_eq, ← tsum_div_const]
  refine tsum_congr (fun q => ?_)
  ring

end BrauerSiegel

end
