module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.DigammaTools.Sharp

@[expose] public section

/-!
# Digamma toolkit: `log Γ` (recurrence, special values, Stirling bounds) and numeric constants
-/

noncomputable section
open Set Filter Topology

namespace CMClassNumber

/-! ## `log Γ`: recurrence, special values, Stirling bounds -/

theorem log_Gamma_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log (Real.Gamma (x + n)) =
      Real.log (Real.Gamma x) + ∑ k ∈ Finset.range n, Real.log (x + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : 0 < x + (n : ℝ) := by positivity
    rw [show x + ((n + 1 : ℕ) : ℝ) = (x + n) + 1 by push_cast; ring, log_Gamma_add_one hxn, ih,
      Finset.sum_range_succ]
    ring

theorem log_Gamma_one : Real.log (Real.Gamma 1) = 0 := by simp

theorem log_Gamma_two : Real.log (Real.Gamma 2) = 0 := by simp

theorem log_Gamma_one_half : Real.log (Real.Gamma (1 / 2)) = Real.log Real.pi / 2 := by
  rw [Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le]

private lemma hasDerivAt_stirlingMain {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t * Real.log t - t - Real.log t / 2)
      (Real.log x - 1 / (2 * x)) x := by
  have h := (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub (hasDerivAt_id x)).sub
    ((Real.hasDerivAt_log hx.ne').div_const 2)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

private lemma stirlingG_antitoneOn :
    AntitoneOn (fun t : ℝ => Real.log (Real.Gamma t) - (t * Real.log t - t - Real.log t / 2))
      (Ioi 0) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun t : ℝ => Real.log (Real.Gamma t) - (t * Real.log t - t - Real.log t / 2))
      (dg t - (Real.log t - 1 / (2 * t))) t :=
    fun t ht => (hasDerivAt_log_Gamma ht).sub (hasDerivAt_stirlingMain ht)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hd t ht).deriv]
    have := dg_le_log_sub (mem_Ioi.mp ht)
    linarith

private lemma stirlingH_monotoneOn :
    MonotoneOn (fun t : ℝ => Real.log (Real.Gamma t) - (t * Real.log t - t - Real.log t / 2)
      - t⁻¹ / 12) (Ioi 0) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun t : ℝ => Real.log (Real.Gamma t) - (t * Real.log t - t - Real.log t / 2) - t⁻¹ / 12)
      (dg t - (Real.log t - 1 / (2 * t)) - -(t ^ 2)⁻¹ / 12) t :=
    fun t ht => ((hasDerivAt_log_Gamma ht).sub (hasDerivAt_stirlingMain ht)).sub
      ((hasDerivAt_inv ht.ne').div_const 12)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hd t ht).deriv]
    have := log_sub_le_dg (mem_Ioi.mp ht)
    have e : 1 / (12 * t ^ 2) = (t ^ 2)⁻¹ / 12 := by ring
    linarith

/-- Stirling difference, upper bound: `log Γ(y) - log Γ(x) ≤ s(y) - s(x)` with
`s(t) = t log t - t - (log t)/2`. -/
theorem log_Gamma_sub_le_stirling {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (Real.Gamma y) - Real.log (Real.Gamma x) ≤
      (y * Real.log y - y - Real.log y / 2) - (x * Real.log x - x - Real.log x / 2) := by
  have := stirlingG_antitoneOn (mem_Ioi.mpr hx) (mem_Ioi.mpr (hx.trans_le hxy)) hxy
  linarith

/-- Stirling difference, lower bound (the gap to the upper bound is `1/(12x) - 1/(12y)`). -/
theorem stirling_le_log_Gamma_sub {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y * Real.log y - y - Real.log y / 2) - (x * Real.log x - x - Real.log x / 2)
      - (1 / (12 * x) - 1 / (12 * y)) ≤
      Real.log (Real.Gamma y) - Real.log (Real.Gamma x) := by
  have := stirlingH_monotoneOn (mem_Ioi.mpr hx) (mem_Ioi.mpr (hx.trans_le hxy)) hxy
  have e1 : 1 / (12 * x) = x⁻¹ / 12 := by ring
  have e2 : 1 / (12 * y) = y⁻¹ / 12 := by ring
  rw [e1, e2]
  linarith

private lemma stirlingG_nat {n : ℕ} (hn : 0 < n) :
    Real.log (Real.Gamma n) - ((n : ℝ) * Real.log n - n - Real.log n / 2) =
      Real.log (Stirling.stirlingSeq n) + Real.log 2 / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := log_Gamma_add_one hn'
  rw [Real.Gamma_nat_eq_factorial] at h1
  have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hs : (√(2 * (n : ℝ))) ≠ 0 := by positivity
  have hp : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  rw [Stirling.stirlingSeq, Real.log_div hf (mul_ne_zero hs hp), Real.log_mul hs hp,
    Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hn'.ne', Real.log_pow,
    Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp, h1]
  ring

private lemma tendsto_stirlingG :
    Tendsto (fun n : ℕ => Real.log (Real.Gamma n) - ((n : ℝ) * Real.log n - n - Real.log n / 2))
      atTop (𝓝 (Real.log (2 * Real.pi) / 2)) := by
  have hpi : (√Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log hpi).add_const (Real.log 2 / 2)
  have e : Real.log (√Real.pi) + Real.log 2 / 2 = Real.log (2 * Real.pi) / 2 := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) Real.pi_ne_zero]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (stirlingG_nat hn).symm

/-- Stirling lower bound: `x log x - x - (log x)/2 + log(2π)/2 ≤ log Γ(x)`. -/
theorem stirling_le_log_Gamma {x : ℝ} (hx : 0 < x) :
    x * Real.log x - x - Real.log x / 2 + Real.log (2 * Real.pi) / 2 ≤
      Real.log (Real.Gamma x) := by
  have h : Real.log (2 * Real.pi) / 2 ≤
      Real.log (Real.Gamma x) - (x * Real.log x - x - Real.log x / 2) := by
    refine le_of_tendsto tendsto_stirlingG ?_
    obtain ⟨N, hN⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxn : x ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    exact stirlingG_antitoneOn (mem_Ioi.mpr hx) (mem_Ioi.mpr (hx.trans_le hxn)) hxn
  linarith

/-- Stirling upper bound: `log Γ(x) ≤ x log x - x - (log x)/2 + log(2π)/2 + 1/(12x)`. -/
theorem log_Gamma_le_stirling {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma x) ≤
      x * Real.log x - x - Real.log x / 2 + Real.log (2 * Real.pi) / 2 + 1 / (12 * x) := by
  have hlim : Tendsto (fun n : ℕ => Real.log (Real.Gamma n) -
      ((n : ℝ) * Real.log n - n - Real.log n / 2) - (n : ℝ)⁻¹ / 12) atTop
      (𝓝 (Real.log (2 * Real.pi) / 2 - 0 / 12)) :=
    tendsto_stirlingG.sub (tendsto_inv_atTop_nhds_zero_nat.div_const 12)
  have h : Real.log (Real.Gamma x) - (x * Real.log x - x - Real.log x / 2) - x⁻¹ / 12 ≤
      Real.log (2 * Real.pi) / 2 - 0 / 12 := by
    refine ge_of_tendsto hlim ?_
    obtain ⟨N, hN⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxn : x ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    exact stirlingH_monotoneOn (mem_Ioi.mpr hx) (mem_Ioi.mpr (hx.trans_le hxn)) hxn
  have e1 : 1 / (12 * x) = x⁻¹ / 12 := by ring
  rw [e1]
  linarith

private lemma stirlingK_antitoneOn :
    AntitoneOn (fun t : ℝ => Real.log (Real.Gamma t) - (t * Real.log t - t - Real.log t / 2)
      - t⁻¹ / 12 + (t ^ 3)⁻¹ / 360) (Ioi 0) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun t : ℝ => Real.log (Real.Gamma t) - (t * Real.log t - t - Real.log t / 2) - t⁻¹ / 12
        + (t ^ 3)⁻¹ / 360)
      (dg t - (Real.log t - 1 / (2 * t)) - -(t ^ 2)⁻¹ / 12 + -(1 / (120 * t ^ 4))) t := by
    intro t ht
    have h3 : HasDerivAt (fun t : ℝ => (t ^ 3)⁻¹ / 360) (-(1 / (120 * t ^ 4))) t := by
      have h := ((hasDerivAt_pow 3 t).inv (pow_ne_zero 3 ht.ne')).div_const 360
      refine h.congr_deriv ?_
      norm_num
      field_simp
      ring
    exact (((hasDerivAt_log_Gamma ht).sub (hasDerivAt_stirlingMain ht)).sub
      ((hasDerivAt_inv ht.ne').div_const 12)).add h3
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hd t ht).deriv]
    have := dg_le_log_sub' (mem_Ioi.mp ht)
    have e : 1 / (12 * t ^ 2) = (t ^ 2)⁻¹ / 12 := by ring
    linarith

/-- Refined Stirling lower bound:
`x log x - x - (log x)/2 + log(2π)/2 + 1/(12x) - 1/(360x³) ≤ log Γ(x)`. -/
theorem stirling_le_log_Gamma' {x : ℝ} (hx : 0 < x) :
    x * Real.log x - x - Real.log x / 2 + Real.log (2 * Real.pi) / 2 + 1 / (12 * x)
      - 1 / (360 * x ^ 3) ≤ Real.log (Real.Gamma x) := by
  have hlim : Tendsto (fun n : ℕ => Real.log (Real.Gamma n) -
      ((n : ℝ) * Real.log n - n - Real.log n / 2) - (n : ℝ)⁻¹ / 12) atTop
      (𝓝 (Real.log (2 * Real.pi) / 2 - 0 / 12)) :=
    tendsto_stirlingG.sub (tendsto_inv_atTop_nhds_zero_nat.div_const 12)
  have h : Real.log (2 * Real.pi) / 2 - 0 / 12 ≤
      Real.log (Real.Gamma x) - (x * Real.log x - x - Real.log x / 2) - x⁻¹ / 12
        + (x ^ 3)⁻¹ / 360 := by
    refine le_of_tendsto hlim ?_
    obtain ⟨N, hN⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxn : x ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    have h1 := stirlingK_antitoneOn (mem_Ioi.mpr hx) (mem_Ioi.mpr (hx.trans_le hxn)) hxn
    have h2 : (0 : ℝ) ≤ ((n : ℝ) ^ 3)⁻¹ / 360 := by positivity
    simp only at h1
    linarith
  have e1 : 1 / (12 * x) = x⁻¹ / 12 := by ring
  have e2 : 1 / (360 * x ^ 3) = (x ^ 3)⁻¹ / 360 := by ring
  rw [e1, e2]
  linarith

/-! ## Numeric constants -/

theorem log_eight : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num

theorem log_twentyfive : Real.log 25 = 2 * Real.log 5 := by
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num

private lemma log_twentyfive_eighths :
    Real.log (25 / 8) = 2 * Real.log 5 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), log_twentyfive, log_eight]

theorem log_pi_lt : Real.log Real.pi < 1.1447301 := by
  have hpi := Real.pi_lt_d6
  have h1 : Real.log Real.pi ≤ Real.log 3.141593 := Real.log_le_log Real.pi_pos hpi.le
  have h := log_sub_log_le_pade (a := 25 / 8) (b := 3.141593) (by norm_num) (by norm_num)
  rw [log_twentyfive_eighths] at h
  have h2 := Real.log_two_gt_d9
  have h5 := Real.log_five_lt_d9
  norm_num at h h1 h2 h5 ⊢
  linarith

theorem log_pi_gt : 1.1447296 < Real.log Real.pi := by
  have hpi := Real.pi_gt_d6
  have h1 : Real.log 3.141592 ≤ Real.log Real.pi := Real.log_le_log (by norm_num) hpi.le
  have h := pade_le_log_sub_log (a := 25 / 8) (b := 3.141592) (by norm_num) (by norm_num)
  rw [log_twentyfive_eighths] at h
  have h2 := Real.log_two_lt_d9
  have h5 := Real.log_five_gt_d9
  norm_num at h h1 h2 h5 ⊢
  linarith

theorem log_two_pi_eq : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
  Real.log_mul (by norm_num) Real.pi_ne_zero

theorem log_two_pi_lt : Real.log (2 * Real.pi) < 1.8378773 := by
  have h2 := Real.log_two_lt_d9
  have h := log_pi_lt
  rw [log_two_pi_eq]
  norm_num at h2 h ⊢
  linarith

theorem log_two_pi_gt : 1.8378767 < Real.log (2 * Real.pi) := by
  have h2 := Real.log_two_gt_d9
  have h := log_pi_gt
  rw [log_two_pi_eq]
  norm_num at h2 h ⊢
  linarith

theorem log_ten : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem eulerMascheroni_lt : Real.eulerMascheroniConstant < 0.577217 := by
  have h := dg_lower' (x := 1) one_pos 9
  have h2 := Real.log_two_gt_d9
  have h5 := Real.log_five_gt_d9
  rw [dg_one] at h
  norm_num [Finset.sum_range_succ, log_ten] at h h2 h5 ⊢
  linarith

theorem eulerMascheroni_gt : 0.577215 < Real.eulerMascheroniConstant := by
  have h := dg_upper'' (x := 1) one_pos 9
  have h2 := Real.log_two_lt_d9
  have h5 := Real.log_five_lt_d9
  rw [dg_one] at h
  norm_num [Finset.sum_range_succ, log_ten] at h h2 h5 ⊢
  linarith

end CMClassNumber
