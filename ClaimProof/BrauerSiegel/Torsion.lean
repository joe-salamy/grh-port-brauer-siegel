module

/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
public import ClaimProof.BrauerSiegel.Defs

@[expose] public section

/-!
# Roots of unity: `w_K` is polynomially bounded by the degree

* `torsionOrder_le`: `w_K ≤ 2 [K:ℚ]²`;
* `tendsto_log_torsionOrder_div_genus`: `log w_K / g_K → 0` along asymptotically exact families.
-/

noncomputable section
open NumberField Filter Topology

namespace BrauerSiegel

/-! ### An elementary lower bound for Euler's totient -/

/-- An odd number is at most the square of its totient. -/
theorem odd_le_totient_sq (n : ℕ) : Odd n → n ≤ n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_odd_iff_even.mpr (Nat.even_pow.mpr ⟨even_two, hk.ne'⟩)) hodd
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ hp]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
    have h2 : q + 3 ≤ (q + 3 - 1) ^ 2 := by
      simp only [show q + 3 - 1 = q + 2 by omega]
      nlinarith
    calc (q + 3) ^ (m + 1) = (q + 3) ^ m * (q + 3) := pow_succ _ _
      _ ≤ (q + 3) ^ m * (q + 3 - 1) ^ 2 := Nat.mul_le_mul_left _ h2
      _ ≤ (q + 3) ^ m * (q + 3) ^ m * (q + 3 - 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.le_mul_self _)
      _ = ((q + 3) ^ m * (q + 3 - 1)) ^ 2 := by ring
  | zero => intro h; simp at h
  | one => intro _; simp
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    rw [Nat.odd_mul] at hodd
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha hodd.1) (ihb hodd.2)

/-- `2 ^ k ≤ 2 φ(2 ^ k)²`. -/
theorem two_pow_le_two_mul_totient_sq (k : ℕ) : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
  rcases k with _ | k
  · simp
  · rw [Nat.totient_prime_pow_succ Nat.prime_two]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.le_mul_self _
    calc 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' _ _
      _ ≤ 2 * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_left _ h2
      _ = 2 * (2 ^ k * (2 - 1)) ^ 2 := by norm_num; ring

/-- The elementary totient bound `n ≤ 2 φ(n)²`. -/
theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm)
  rw [Nat.totient_mul hcop, mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul (two_pow_le_two_mul_totient_sq k) (odd_le_totient_sq m hm)

/-! ### The number of roots of unity of a number field -/

/-- `φ(w_K) ≤ [K:ℚ]`: the field `K` contains a primitive `w_K`-th root of unity, whose minimal
polynomial over `ℚ` is the cyclotomic polynomial. -/
theorem totient_torsionOrder_le_finrank (K : Type) [Field K] [NumberField K] :
    (NumberField.Units.torsionOrder K).totient ≤ Module.finrank ℚ K := by
  obtain ⟨μ, hμ⟩ : ∃ μ : NumberField.Units.torsion K,
      orderOf μ = NumberField.Units.torsionOrder K := IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  replace hμ := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have h := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) hμ hμ
    (Polynomial.cyclotomic.irreducible_rat
      (by rw [Nat.lcm_self]; exact NumberField.Units.torsionOrder_pos K))
  rwa [Nat.lcm_self] at h

/-- The number `w_K` of roots of unity of a number field is at most `2 [K:ℚ]²`. -/
theorem torsionOrder_le (K : Type) [Field K] [NumberField K] :
    (NumberField.Units.torsionOrder K : ℝ) ≤ 2 * (Module.finrank ℚ K : ℝ) ^ 2 := by
  have h3 : NumberField.Units.torsionOrder K ≤ 2 * (Module.finrank ℚ K) ^ 2 :=
    (le_two_mul_totient_sq _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (totient_torsionOrder_le_finrank K) 2))
  exact_mod_cast h3

theorem log_torsionOrder_le (K : Type) [Field K] [NumberField K] :
    Real.log (NumberField.Units.torsionOrder K) ≤
      Real.log 2 + 2 * Real.log (Module.finrank ℚ K) := by
  have hn : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hw : (0 : ℝ) < NumberField.Units.torsionOrder K := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  calc Real.log (NumberField.Units.torsionOrder K)
      ≤ Real.log (2 * (Module.finrank ℚ K : ℝ) ^ 2) := Real.log_le_log hw (torsionOrder_le K)
    _ = Real.log 2 + 2 * Real.log (Module.finrank ℚ K) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring

/-! ### Along asymptotically exact families -/

theorem tendsto_finrank_div_genus {K : ℕ → Type} [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    {φR φC : ℝ} {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K φR φC φ) :
    Tendsto (fun j => (Module.finrank ℚ (K j) : ℝ) / genus (K j)) atTop (𝓝 (φR + 2 * φC)) := by
  refine (h.real.add (h.complex.const_mul 2)).congr fun j => ?_
  rw [← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K j)]
  push_cast
  ring

/-- `log x ≤ 2 √x` for `x > 0`. -/
theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- `√[K:ℚ] / g → 0` along an asymptotically exact family. -/
theorem tendsto_sqrt_finrank_div_genus {K : ℕ → Type} [∀ j, Field (K j)]
    [∀ j, NumberField (K j)] {φR φC : ℝ} {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K φR φC φ) :
    Tendsto (fun j => Real.sqrt (Module.finrank ℚ (K j)) / genus (K j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => Real.sqrt ((Module.finrank ℚ (K j) : ℝ) / genus (K j))) atTop
      (𝓝 (Real.sqrt (φR + 2 * φC))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_finrank_div_genus h)
  have h2 : Tendsto (fun j => (Real.sqrt (genus (K j)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h.genus_tendsto)
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h.genus_tendsto.eventually_gt_atTop 0] with j hj
  rw [Real.sqrt_div' _ hj.le, ← div_eq_mul_inv, div_div, Real.mul_self_sqrt hj.le]

theorem tendsto_log_torsionOrder_div_genus {K : ℕ → Type} [∀ j, Field (K j)]
    [∀ j, NumberField (K j)] {φR φC : ℝ} {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K φR φC φ) :
    Tendsto (fun j => Real.log (NumberField.Units.torsionOrder (K j)) / genus (K j)) atTop
      (𝓝 0) := by
  have hs := tendsto_sqrt_finrank_div_genus h
  have hg : Tendsto (fun j => Real.log 2 / genus (K j)) atTop (𝓝 0) :=
    h.genus_tendsto.const_div_atTop _
  have hu : Tendsto (fun j => Real.log 2 / genus (K j) +
      4 * (Real.sqrt (Module.finrank ℚ (K j)) / genus (K j))) atTop (𝓝 0) := by
    simpa using hg.add (hs.const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.genus_tendsto.eventually_gt_atTop 0] with j hj
    exact div_nonneg (Real.log_natCast_nonneg _) hj.le
  · filter_upwards [h.genus_tendsto.eventually_gt_atTop 0] with j hj
    have hn : (0 : ℝ) < Module.finrank ℚ (K j) := by exact_mod_cast Module.finrank_pos
    have h1 := log_torsionOrder_le (K j)
    have h2 := log_le_two_mul_sqrt hn
    rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hj]
    linarith

end BrauerSiegel

end
