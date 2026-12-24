module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# PLA (4): monotone modulus under left shifts gives `Re (E'/E) ≥ 0`
-/

open Complex Filter Set
open scoped Topology

namespace CMClassNumber.PLA

theorem re_logDeriv_nonneg_of_shift {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hshift : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 1 / 2 + a / 2 ≤ s.re → ‖E (s - a)‖ ≤ ‖E s‖) :
    ∀ s : ℂ, 1 / 2 < s.re → 0 ≤ (deriv E s / E s).re := by
  intro s hs
  have h1 : HasDerivAt (fun w : ℂ => s + w) 1 ((0 : ℝ) : ℂ) := (hasDerivAt_id _).const_add s
  have h2 : HasDerivAt E (deriv E s) (s + ((0 : ℝ) : ℂ)) := by
    simpa using (hE s).hasDerivAt
  have h3 : HasDerivAt (fun w : ℂ => E (s + w)) (deriv E s * 1) ((0 : ℝ) : ℂ) :=
    HasDerivAt.comp _ h2 h1
  have h4 : HasDerivAt (fun t : ℝ => E (s + (t : ℂ))) (deriv E s * 1) (0 : ℝ) := h3.comp_ofReal
  have h5 := h4.norm_sq
  have h6 := h5.tendsto_slope_zero_left
  have hpos : 0 < 2 * (s.re - 1 / 2) := by linarith
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      0 ≤ t⁻¹ • (‖E (s + ((0 + t : ℝ) : ℂ))‖ ^ 2 - ‖E (s + ((0 : ℝ) : ℂ))‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hpos)] with t ht
    have hsh := hshift (-t) (by linarith [ht.2]) s (by linarith [ht.1])
    have e : s - ((-t : ℝ) : ℂ) = s + (((0 : ℝ) + t : ℝ) : ℂ) := by push_cast; ring
    rw [e] at hsh
    have e0 : ‖E s‖ = ‖E (s + ((0 : ℝ) : ℂ))‖ := by simp
    rw [e0] at hsh
    have hsq : ‖E (s + (((0 : ℝ) + t : ℝ) : ℂ))‖ ^ 2 ≤ ‖E (s + ((0 : ℝ) : ℂ))‖ ^ 2 := by
      gcongr
    have ht' : t⁻¹ ≤ 0 := inv_nonpos.mpr ht.2.le
    rw [smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos ht' (by linarith)
  have hd := ge_of_tendsto h6 hev
  rw [Complex.inner] at hd
  simp only [ofReal_zero, add_zero, mul_one] at hd
  rw [Complex.div_re]
  have h7 : (deriv E s * (starRingEnd ℂ) (E s)).re =
      (deriv E s).re * (E s).re + (deriv E s).im * (E s).im := by
    simp [Complex.mul_re]
  have h8 := Complex.normSq_nonneg (E s)
  have h9 : (deriv E s).re * (E s).re / normSq (E s) + (deriv E s).im * (E s).im / normSq (E s) =
      (deriv E s * (starRingEnd ℂ) (E s)).re / normSq (E s) := by
    rw [h7]; ring
  rw [h9]
  exact div_nonneg (by linarith) h8

end CMClassNumber.PLA
