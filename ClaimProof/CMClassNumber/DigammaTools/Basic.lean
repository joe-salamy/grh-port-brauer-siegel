module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# Digamma toolkit

Elementary facts and explicit bounds for the real digamma function `dg = Γ'/Γ` and `log Γ`,
for use in explicit numerics.
-/

noncomputable section
open Set Filter Topology

namespace CMClassNumber

/-! ## Basics -/

theorem neg_nat_ne_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) :=
  ((neg_nonpos.mpr m.cast_nonneg).trans_lt hx).ne'

theorem differentiableAt_Gamma_of_pos {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma (neg_nat_ne_of_pos hx)

theorem hasDerivAt_log_Gamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (Real.Gamma t)) (dg x) x :=
  (differentiableAt_Gamma_of_pos hx).hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'

theorem hasDerivAt_log_comp_Gamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.log ∘ Real.Gamma) (dg x) x :=
  hasDerivAt_log_Gamma hx

theorem deriv_log_comp_Gamma {x : ℝ} (hx : 0 < x) : deriv (Real.log ∘ Real.Gamma) x = dg x :=
  (hasDerivAt_log_comp_Gamma hx).deriv

/-- `log Γ(x+1) = log x + log Γ(x)`. -/
theorem log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

theorem dg_add_one {x : ℝ} (hx : 0 < x) : dg (x + 1) = dg x + 1 / x := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have h1 : HasDerivAt (fun t => Real.log (Real.Gamma (t + 1))) (dg (x + 1)) x :=
    (hasDerivAt_log_Gamma hx1).comp_add_const x 1
  have h2 : HasDerivAt (fun t => Real.log t + Real.log (Real.Gamma t)) (x⁻¹ + dg x) x :=
    (Real.hasDerivAt_log hx.ne').add (hasDerivAt_log_Gamma hx)
  have he : (fun t => Real.log (Real.Gamma (t + 1))) =ᶠ[𝓝 x]
      (fun t => Real.log t + Real.log (Real.Gamma t)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact log_Gamma_add_one ht
  have := h1.unique (h2.congr_of_eventuallyEq he)
  rw [this]; ring

theorem dg_monotoneOn : MonotoneOn dg (Set.Ioi 0) := by
  have h := Real.convexOn_log_Gamma.monotoneOn_deriv
    (fun x hx => (hasDerivAt_log_comp_Gamma (mem_Ioi.mp hx)).differentiableAt)
  intro x hx y hy hxy
  have := h hx hy hxy
  rwa [deriv_log_comp_Gamma hx, deriv_log_comp_Gamma hy] at this

theorem dg_le_log {x : ℝ} (hx : 0 < x) : dg x ≤ Real.log x := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have h := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt (mem_Ioi.mpr hx) (mem_Ioi.mpr hx1)
    (by linarith : x < x + 1) (hasDerivAt_log_comp_Gamma hx)
  rw [slope_def_field] at h
  simp only [Function.comp_apply] at h
  rw [log_Gamma_add_one hx, show x + 1 - x = 1 by ring, div_one] at h
  linarith

theorem log_le_dg_add_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ dg (x + 1) := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (mem_Ioi.mpr hx) (mem_Ioi.mpr hx1)
    (by linarith : x < x + 1) (hasDerivAt_log_comp_Gamma hx1)
  rw [slope_def_field] at h
  simp only [Function.comp_apply] at h
  rw [log_Gamma_add_one hx, show x + 1 - x = 1 by ring, div_one] at h
  linarith

theorem log_sub_inv_le_dg {x : ℝ} (hx : 0 < x) : Real.log x - 1 / x ≤ dg x := by
  have h := log_le_dg_add_one hx
  rw [dg_add_one hx] at h
  linarith

theorem dg_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    dg (x + n) = dg x + ∑ k ∈ Finset.range n, 1 / (x + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : 0 < x + (n : ℝ) := by positivity
    rw [show x + ((n + 1 : ℕ) : ℝ) = (x + n) + 1 by push_cast; ring, dg_add_one hxn, ih,
      Finset.sum_range_succ]
    ring

theorem log_Gamma_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (Real.Gamma y) - Real.log (Real.Gamma x) ≤ dg y * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hy : 0 < y := hx.trans hlt
  have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (mem_Ioi.mpr hx) (mem_Ioi.mpr hy)
    hlt (hasDerivAt_log_comp_Gamma hy)
  rw [slope_def_field] at h
  simp only [Function.comp_apply] at h
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp h

theorem le_log_Gamma_sub {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    dg x * (y - x) ≤ Real.log (Real.Gamma y) - Real.log (Real.Gamma x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hy : 0 < y := hx.trans hlt
  have h := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt (mem_Ioi.mpr hx) (mem_Ioi.mpr hy)
    hlt (hasDerivAt_log_comp_Gamma hx)
  rw [slope_def_field] at h
  simp only [Function.comp_apply] at h
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp h

theorem dg_one : dg 1 = -Real.eulerMascheroniConstant := by
  rw [dg, Real.hasDerivAt_Gamma_one.deriv, Real.Gamma_one, div_one]

theorem dg_one_half : dg (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  have hpi : (√Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [dg, Real.hasDerivAt_Gamma_one_half.deriv, Real.Gamma_one_half_eq]
  field_simp
  ring

/-- Lower bound for `dg x` after `n` shifts (gap to `dg_upper` is `1 / (x + n)`). -/
theorem dg_lower {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log (x + n) - 1 / (x + n) - ∑ k ∈ Finset.range n, 1 / (x + k) ≤ dg x := by
  have hxn : 0 < x + (n : ℝ) := by positivity
  have h := log_sub_inv_le_dg hxn
  rw [dg_add_nat hx n] at h
  linarith

/-- Upper bound for `dg x` after `n` shifts. -/
theorem dg_upper {x : ℝ} (hx : 0 < x) (n : ℕ) :
    dg x ≤ Real.log (x + n) - ∑ k ∈ Finset.range n, 1 / (x + k) := by
  have hxn : 0 < x + (n : ℝ) := by positivity
  have h := dg_le_log hxn
  rw [dg_add_nat hx n] at h
  linarith

end CMClassNumber
