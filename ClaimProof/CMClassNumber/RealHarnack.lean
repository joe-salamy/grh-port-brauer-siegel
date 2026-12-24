module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# Real Harnack inequalities from a derivative bound, and their integrated forms

Pure real analysis.  If `|T'(x)| ≤ T(x)/(x - c)` on `(c, ∞)` then `t ↦ T t/(t - c)` is antitone and
`t ↦ (t - c) T t` is monotone there (`harnack_of_deriv_bound`).  If moreover `L' = T`, comparing `L`
with `(y - c) T y log (t - c)` and with `T y (t - c)² / (2 (y - c))` on `[x, y]` gives the integrated
bounds (`integrated_bounds`), specialised at `c = 1/2`, `x = 1` in `integrated_upper_half` and
`integrated_lower_half` (the constants are `Params.lam` and `Params.c'`).
-/

namespace CMClassNumber

set_option linter.unusedVariables false in
/-- Harnack inequality on `(c, ∞)` from the Schwarz–Pick derivative bound. -/
theorem harnack_of_deriv_bound {T : ℝ → ℝ} {c : ℝ}
    (hT : ∀ x, c < x → DifferentiableAt ℝ T x) (h0 : ∀ x, c < x → 0 ≤ T x)
    (hd : ∀ x, c < x → |deriv T x| ≤ T x / (x - c)) {x y : ℝ} (hx : c < x) (hxy : x ≤ y) :
    (x - c) * T y ≤ (y - c) * T x ∧ (x - c) * T x ≤ (y - c) * T y := by
  have hcy : c < y := lt_of_lt_of_le hx hxy
  have hmem : ∀ t ∈ Set.Icc x y, c < t := fun t ht => lt_of_lt_of_le hx ht.1
  have hA : ∀ t, c < t → HasDerivAt (fun t => T t / (t - c))
      ((deriv T t * (t - c) - T t * 1) / (t - c) ^ 2) t := fun t ht =>
    (hT t ht).hasDerivAt.div ((hasDerivAt_id' t).sub_const c) (sub_ne_zero.mpr ht.ne')
  have hB : ∀ t, c < t → HasDerivAt (fun t => (t - c) * T t)
      (1 * T t + (t - c) * deriv T t) t := fun t ht =>
    ((hasDerivAt_id' t).sub_const c).mul (hT t ht).hasDerivAt
  have hbd : ∀ t, c < t → deriv T t * (t - c) ≤ T t ∧ -T t ≤ deriv T t * (t - c) := by
    intro t ht
    have hpos : 0 < t - c := sub_pos.mpr ht
    have h := hd t ht
    rw [le_div_iff₀ hpos] at h
    have h2 : |deriv T t * (t - c)| ≤ T t := by rwa [abs_mul, abs_of_pos hpos]
    exact ⟨(abs_le.mp h2).2, (abs_le.mp h2).1⟩
  have hanti : AntitoneOn (fun t => T t / (t - c)) (Set.Icc x y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x y)
    · exact fun t ht => (hA t (hmem t ht)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht =>
        (hA t (hmem t (Set.Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have htc := hmem t (Set.Ioo_subset_Icc_self ht)
      rw [(hA t htc).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      linarith [(hbd t htc).1]
  have hmono : MonotoneOn (fun t => (t - c) * T t) (Set.Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
    · exact fun t ht => (hB t (hmem t ht)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht =>
        (hB t (hmem t (Set.Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have htc := hmem t (Set.Ioo_subset_Icc_self ht)
      rw [(hB t htc).deriv]
      linarith [(hbd t htc).2]
  have h1 : T y / (y - c) ≤ T x / (x - c) :=
    hanti (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  have h2 : (x - c) * T x ≤ (y - c) * T y :=
    hmono (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  refine ⟨?_, h2⟩
  rw [div_le_div_iff₀ (sub_pos.mpr hcy) (sub_pos.mpr hx)] at h1
  linarith

/-- Integrated Harnack bounds for a primitive `L` of `T`. -/
theorem integrated_bounds {L T : ℝ → ℝ} {c : ℝ}
    (hL : ∀ x, c < x → HasDerivAt L (T x) x)
    (hH : ∀ x y, c < x → x ≤ y → (x - c) * T y ≤ (y - c) * T x ∧ (x - c) * T x ≤ (y - c) * T y)
    {x y : ℝ} (hx : c < x) (hxy : x ≤ y) :
    L y - L x ≤ (y - c) * Real.log ((y - c) / (x - c)) * T y ∧
    T y * ((y - c) ^ 2 - (x - c) ^ 2) / (2 * (y - c)) ≤ L y - L x := by
  have hcy : c < y := lt_of_lt_of_le hx hxy
  have hypos : 0 < y - c := sub_pos.mpr hcy
  have hxpos : 0 < x - c := sub_pos.mpr hx
  have hmem : ∀ t ∈ Set.Icc x y, c < t := fun t ht => lt_of_lt_of_le hx ht.1
  have hφ : ∀ t, c < t → HasDerivAt (fun t => L t - (y - c) * T y * Real.log (t - c))
      (T t - (y - c) * T y * (1 / (t - c))) t := fun t ht =>
    (hL t ht).sub ((((hasDerivAt_id' t).sub_const c).log (sub_ne_zero.mpr ht.ne')).const_mul _)
  have hψ : ∀ t, c < t → HasDerivAt (fun t => L t - T y / (2 * (y - c)) * (t - c) ^ 2)
      (T t - T y * (t - c) / (y - c)) t := by
    intro t ht
    have h := (hL t ht).sub
      ((((hasDerivAt_id' t).sub_const c).pow 2).const_mul (T y / (2 * (y - c))))
    convert h using 1
    have hne : y - c ≠ 0 := hypos.ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp
  have hanti : AntitoneOn (fun t => L t - (y - c) * T y * Real.log (t - c)) (Set.Icc x y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x y)
    · exact fun t ht => (hφ t (hmem t ht)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht =>
        (hφ t (hmem t (Set.Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have htc := hmem t (Set.Ioo_subset_Icc_self ht)
      have htpos : 0 < t - c := sub_pos.mpr htc
      rw [(hφ t htc).deriv, mul_one_div, sub_nonpos, le_div_iff₀ htpos]
      linarith [(hH t y htc ht.2.le).2]
  have hmono : MonotoneOn (fun t => L t - T y / (2 * (y - c)) * (t - c) ^ 2) (Set.Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
    · exact fun t ht => (hψ t (hmem t ht)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht =>
        (hψ t (hmem t (Set.Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have htc := hmem t (Set.Ioo_subset_Icc_self ht)
      rw [(hψ t htc).deriv, sub_nonneg, div_le_iff₀ hypos]
      linarith [(hH t y htc ht.2.le).1]
  have h1 : L y - (y - c) * T y * Real.log (y - c) ≤ L x - (y - c) * T y * Real.log (x - c) :=
    hanti (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  have h2 : L x - T y / (2 * (y - c)) * (x - c) ^ 2 ≤ L y - T y / (2 * (y - c)) * (y - c) ^ 2 :=
    hmono (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  constructor
  · rw [Real.log_div hypos.ne' hxpos.ne']
    have e : (y - c) * (Real.log (y - c) - Real.log (x - c)) * T y =
        (y - c) * T y * Real.log (y - c) - (y - c) * T y * Real.log (x - c) := by ring
    rw [e]
    linarith
  · have e : T y * ((y - c) ^ 2 - (x - c) ^ 2) / (2 * (y - c)) =
        T y / (2 * (y - c)) * (y - c) ^ 2 - T y / (2 * (y - c)) * (x - c) ^ 2 := by ring
    rw [e]
    linarith

/-- `integrated_bounds` (upper bound) at `c = 1/2`, `x = 1`; the constant is `Params.lam`. -/
theorem integrated_upper_half {L T : ℝ → ℝ}
    (hL : ∀ x, (1 / 2 : ℝ) < x → HasDerivAt L (T x) x)
    (hH : ∀ x y, (1 / 2 : ℝ) < x → x ≤ y →
      (x - 1 / 2) * T y ≤ (y - 1 / 2) * T x ∧ (x - 1 / 2) * T x ≤ (y - 1 / 2) * T y)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    L σ - L 1 ≤ (σ - 1 / 2) * Real.log (2 * σ - 1) * T σ := by
  have h := (integrated_bounds hL hH (x := 1) (y := σ) (by norm_num) hσ).1
  have e : (σ - 1 / 2) / (1 - 1 / 2 : ℝ) = 2 * σ - 1 := by ring
  rwa [e] at h

/-- `integrated_bounds` (lower bound) at `c = 1/2`, `x = 1`; the constant is `Params.c'`. -/
theorem integrated_lower_half {L T : ℝ → ℝ}
    (hL : ∀ x, (1 / 2 : ℝ) < x → HasDerivAt L (T x) x)
    (hH : ∀ x y, (1 / 2 : ℝ) < x → x ≤ y →
      (x - 1 / 2) * T y ≤ (y - 1 / 2) * T x ∧ (x - 1 / 2) * T x ≤ (y - 1 / 2) * T y)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    (σ * (σ - 1) / (2 * σ - 1)) * T σ ≤ L σ - L 1 := by
  have h := (integrated_bounds hL hH (x := 1) (y := σ) (by norm_num) hσ).2
  have hne : (2 * σ - 1 : ℝ) ≠ 0 := by linarith
  have hne' : (2 * (σ - 1 / 2) : ℝ) ≠ 0 := by linarith
  have e : T σ * ((σ - 1 / 2) ^ 2 - (1 - 1 / 2 : ℝ) ^ 2) / (2 * (σ - 1 / 2)) =
      (σ * (σ - 1) / (2 * σ - 1)) * T σ := by
    field_simp
    ring
  rwa [e] at h

/-- The two half-line specialisations in terms of `Params`. -/
theorem integrated_upper_params {L T : ℝ → ℝ} (p : Params)
    (hL : ∀ x, (1 / 2 : ℝ) < x → HasDerivAt L (T x) x)
    (hH : ∀ x y, (1 / 2 : ℝ) < x → x ≤ y →
      (x - 1 / 2) * T y ≤ (y - 1 / 2) * T x ∧ (x - 1 / 2) * T x ≤ (y - 1 / 2) * T y)
    (hσ : 1 ≤ p.σ) : L p.σ - L 1 ≤ p.lam * T p.σ :=
  integrated_upper_half hL hH hσ

theorem integrated_lower_params {L T : ℝ → ℝ} (p : Params)
    (hL : ∀ x, (1 / 2 : ℝ) < x → HasDerivAt L (T x) x)
    (hH : ∀ x y, (1 / 2 : ℝ) < x → x ≤ y →
      (x - 1 / 2) * T y ≤ (y - 1 / 2) * T x ∧ (x - 1 / 2) * T x ≤ (y - 1 / 2) * T y)
    (hσ' : 1 ≤ p.σ') : p.c' * T p.σ' ≤ L p.σ' - L 1 :=
  integrated_lower_half hL hH hσ'

end CMClassNumber

