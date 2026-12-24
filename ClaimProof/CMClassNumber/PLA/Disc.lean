module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# PLA (1): lower bound for a zero-free holomorphic function on a disc

Holomorphic logarithm on a ball (primitive of `f'/f`) + Borel–Carathéodory.
-/

open Complex Metric Set

namespace CMClassNumber.PLA

/-- A zero-free holomorphic function on a ball centred at `0` is `f 0 * exp G` with `G 0 = 0`. -/
theorem exists_log_on_ball {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (hne : ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0) (hR : 0 < R) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧ G 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) R, f z = f 0 * exp (G z) := by
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball 0 R) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨G, hG0, hG⟩ := hd.isExactOn_ball.with_val_at 0 0
  have hGd : DifferentiableOn ℂ G (ball 0 R) :=
    fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  refine ⟨G, hGd, hG0, ?_⟩
  have hφ : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt (fun z => f z * exp (-G z)) 0 z := by
    intro z hz
    have h1 : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h3 := h1.mul (hG z hz).neg.cexp
    convert h3 using 1
    have := hne z hz
    field_simp
    ring
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  intro z hz
  have hconst : f z * exp (-G z) = f 0 * exp (-G 0) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun w hw => (hφ w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hφ w hw).deriv) hz h0
  rw [hG0, neg_zero, exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← exp_add]
  simp

/-- Harnack-type lower bound on a disc centred at `0`. -/
theorem norm_lower_of_zeroFree_ball0 {f : ℂ → ℂ} {R r L : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hne : ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0)
    (hr : 0 ≤ r) (hrR : r < R) (hL : 0 < L)
    (hup : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ Real.exp L) (hlow : Real.exp (-L) ≤ ‖f 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ r) : Real.exp (-(L * (1 + 4 * r / (R - r)))) ≤ ‖f z‖ := by
  have hR : 0 < R := hr.trans_lt hrR
  obtain ⟨G, hGd, hG0, hG⟩ := exists_log_on_ball hf hne hR
  have hzR : z ∈ ball (0 : ℂ) R := by simpa using hz.trans_lt hrR
  have hre : MapsTo G (ball 0 R) {w | w.re ≤ 2 * L} := by
    intro w hw
    have h2 : ‖f w‖ = ‖f 0‖ * Real.exp (G w).re := by
      rw [hG w hw, norm_mul, Complex.norm_exp]
    have h4 : Real.exp (-L) * Real.exp (G w).re ≤ Real.exp L := by
      calc Real.exp (-L) * Real.exp (G w).re ≤ ‖f 0‖ * Real.exp (G w).re := by gcongr
        _ = ‖f w‖ := h2.symm
        _ ≤ _ := hup w hw
    rw [← Real.exp_add, Real.exp_le_exp] at h4
    show (G w).re ≤ 2 * L
    linarith
  have hBC := Complex.borelCaratheodory_zero (by positivity : 0 < 2 * L) hGd hre hR hzR hG0
  have h1 : 0 < R - r := by linarith
  have h2 : 0 < R - ‖z‖ := by linarith
  have hzr : ‖z‖ / (R - ‖z‖) ≤ r / (R - r) := by
    rw [div_le_div_iff₀ h2 h1]
    nlinarith [mul_le_mul_of_nonneg_right hz hR.le]
  have hGz : ‖G z‖ ≤ 4 * L * r / (R - r) := by
    calc ‖G z‖ ≤ 2 * (2 * L) * ‖z‖ / (R - ‖z‖) := hBC
      _ = 4 * L * (‖z‖ / (R - ‖z‖)) := by ring
      _ ≤ 4 * L * (r / (R - r)) := by gcongr
      _ = _ := by ring
  have h5 : -(4 * L * r / (R - r)) ≤ (G z).re := by
    have h6 := Complex.abs_re_le_norm (G z)
    have h7 := neg_abs_le (G z).re
    linarith
  rw [hG z hzR, norm_mul, Complex.norm_exp]
  calc Real.exp (-(L * (1 + 4 * r / (R - r))))
      = Real.exp (-L) * Real.exp (-(4 * L * r / (R - r))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ ‖f 0‖ * Real.exp (G z).re := by gcongr

/-- Harnack-type lower bound for a zero-free holomorphic function on a disc: if `E ≠ 0` and
`‖E‖ ≤ exp L` on `ball s₀ R` and `exp (-L) ≤ ‖E s₀‖`, then
`exp (-L (1 + 4 r / (R - r))) ≤ ‖E z‖` for `‖z - s₀‖ ≤ r < R`. -/
theorem norm_lower_of_zeroFree_ball {E : ℂ → ℂ} {s₀ : ℂ} {R r L : ℝ}
    (hE : DifferentiableOn ℂ E (ball s₀ R)) (hne : ∀ z ∈ ball s₀ R, E z ≠ 0)
    (hr : 0 ≤ r) (hrR : r < R) (hL : 0 < L)
    (hup : ∀ z ∈ ball s₀ R, ‖E z‖ ≤ Real.exp L) (hlow : Real.exp (-L) ≤ ‖E s₀‖)
    {z : ℂ} (hz : ‖z - s₀‖ ≤ r) : Real.exp (-(L * (1 + 4 * r / (R - r)))) ≤ ‖E z‖ := by
  have hmem : ∀ w ∈ ball (0 : ℂ) R, s₀ + w ∈ ball s₀ R := by
    intro w hw
    simpa using hw
  have key := norm_lower_of_zeroFree_ball0 (f := fun w => E (s₀ + w)) (R := R) (r := r) (L := L)
    ?_ ?_ hr hrR hL ?_ (by simpa using hlow) hz
  · simpa using key
  · intro w hw
    have hd := hE.differentiableAt (isOpen_ball.mem_nhds (hmem w hw))
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => s₀ + w) w := by fun_prop
    exact (hd.comp w hd2).differentiableWithinAt
  · intro w hw; exact hne _ (hmem w hw)
  · intro w hw; exact hup _ (hmem w hw)

end CMClassNumber.PLA
