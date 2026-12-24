module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# Schwarz–Pick for self-maps of a half-plane (Cayley transform route)

If `f` is holomorphic on `{c < re z}` with `0 ≤ re f` there, then
`‖f' z‖ ≤ re (f z) / (re z - c)`.
-/

open Complex Metric Set
open scoped ComplexConjugate

namespace CMClassNumber.SchwarzPickA

/-- Cayley parametrisation of the half-plane `{c < re}` (with `R = re z - c`) by the unit disc,
sending `0` to `z`. -/
noncomputable def cay (z : ℂ) (R : ℝ) (ζ : ℂ) : ℂ := z + (R : ℂ) * (2 * ζ / (1 - ζ))

lemma one_sub_ne_zero {ζ : ℂ} (hζ : ‖ζ‖ < 1) : (1 : ℂ) - ζ ≠ 0 := by
  intro h
  have h1 : ζ = 1 := (sub_eq_zero.mp h).symm
  rw [h1] at hζ
  simp at hζ

lemma neg_one_lt_re_two_mul_div {ζ : ℂ} (hζ : ‖ζ‖ < 1) : -1 < (2 * ζ / (1 - ζ)).re := by
  have hne := one_sub_ne_zero hζ
  have hN : 0 < normSq (1 - ζ) := normSq_pos.mpr hne
  have h1 : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
    have h2 := Complex.sq_norm ζ
    rw [normSq_apply] at h2
    nlinarith [norm_nonneg ζ]
  have hN' : normSq (1 - ζ) = (1 - ζ.re) ^ 2 + ζ.im ^ 2 := by
    rw [normSq_apply]; simp; ring
  rw [div_re]
  simp only [mul_re, sub_re, one_re, sub_im, one_im, mul_im, re_ofNat, im_ofNat]
  rw [← add_div, lt_div_iff₀ hN, hN']
  nlinarith

lemma cay_re_gt {z : ℂ} {c : ℝ} (hz : c < z.re) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    c < (cay z (z.re - c) ζ).re := by
  have h1 := neg_one_lt_re_two_mul_div hζ
  have h2 : (cay z (z.re - c) ζ).re = z.re + (z.re - c) * (2 * ζ / (1 - ζ)).re := by
    simp only [cay, add_re, re_ofReal_mul]
  rw [h2]
  nlinarith [sub_pos.mpr hz]

lemma norm_cayley_lt_one {w a : ℂ} (hw : 0 < w.re) (ha : 0 < a.re) :
    ‖(w - a) / (w + conj a)‖ < 1 := by
  have hne : w + conj a ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
    linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
  nlinarith [mul_pos hw ha]

/-- The Cayley map of the right half-plane onto the unit disc sending `a` to `0`. -/
noncomputable def phi (a w : ℂ) : ℂ := (w - a) / (w + conj a)

lemma add_conj_ne_zero {w a : ℂ} (hw : 0 ≤ w.re) (ha : 0 < a.re) : w + conj a ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp at h1
  linarith

lemma cay_zero (z : ℂ) (R : ℝ) : cay z R 0 = z := by simp [cay]

lemma hasDerivAt_cay_zero (z : ℂ) (R : ℝ) : HasDerivAt (cay z R) (2 * (R : ℂ)) 0 := by
  have hnum : HasDerivAt (fun ζ : ℂ => 2 * ζ) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
  have hden : HasDerivAt (fun ζ : ℂ => 1 - ζ) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have h2 : HasDerivAt (fun ζ : ℂ => 2 * ζ / (1 - ζ))
      ((2 * (1 - 0) - 2 * 0 * (-1)) / (1 - 0) ^ 2) 0 := hnum.div hden (by simp)
  have h3 : HasDerivAt (fun ζ : ℂ => z + (R : ℂ) * (2 * ζ / (1 - ζ)))
      ((R : ℂ) * ((2 * (1 - 0) - 2 * 0 * (-1)) / (1 - 0) ^ 2)) 0 :=
    (h2.const_mul (R : ℂ)).const_add z
  have h4 : cay z R = fun ζ : ℂ => z + (R : ℂ) * (2 * ζ / (1 - ζ)) := rfl
  rw [h4]
  convert h3 using 1
  norm_num
  ring

lemma differentiableAt_cay (z : ℂ) (R : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    DifferentiableAt ℂ (cay z R) ζ := by
  have hne := one_sub_ne_zero hζ
  have h4 : cay z R = fun ζ : ℂ => z + (R : ℂ) * (2 * ζ / (1 - ζ)) := rfl
  rw [h4]
  exact (((differentiableAt_id.const_mul 2).div (differentiableAt_id.const_sub 1) hne).const_mul
    _).const_add _

lemma hasDerivAt_phi {a : ℂ} (ha : 0 < a.re) : HasDerivAt (phi a) (1 / (a + conj a)) a := by
  have hane : a + conj a ≠ 0 := add_conj_ne_zero ha.le ha
  have hnum : HasDerivAt (fun w : ℂ => w - a) 1 a := (hasDerivAt_id a).sub_const a
  have hden : HasDerivAt (fun w : ℂ => w + conj a) 1 a := (hasDerivAt_id a).add_const _
  have h2 : HasDerivAt (fun w : ℂ => (w - a) / (w + conj a))
      ((1 * (a + conj a) - (a - a) * 1) / (a + conj a) ^ 2) a := hnum.div hden hane
  have h4 : phi a = fun w : ℂ => (w - a) / (w + conj a) := rfl
  rw [h4]
  convert h2 using 1
  field_simp
  ring

lemma differentiableAt_phi {a w : ℂ} (hw : 0 ≤ w.re) (ha : 0 < a.re) :
    DifferentiableAt ℂ (phi a) w := by
  have hne : w + conj a ≠ 0 := add_conj_ne_zero hw ha
  have h4 : phi a = fun w : ℂ => (w - a) / (w + conj a) := rfl
  rw [h4]
  exact (differentiableAt_id.sub_const a).div (differentiableAt_id.add_const _) hne

lemma norm_add_conj {a : ℂ} (ha : 0 < a.re) : ‖a + conj a‖ = 2 * a.re := by
  rw [Complex.add_conj, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- The `ε`-version of Schwarz–Pick on a half-plane. -/
theorem norm_deriv_mul_le_add {f : ℂ → ℂ} {c : ℝ}
    (hf : DifferentiableOn ℂ f {z | c < z.re}) (hre : ∀ z : ℂ, c < z.re → 0 ≤ (f z).re)
    {z : ℂ} (hz : c < z.re) {ε : ℝ} (hε : 0 < ε) :
    ‖deriv f z‖ * (z.re - c) ≤ (f z).re + ε := by
  have hRpos : 0 < z.re - c := sub_pos.mpr hz
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = z.re - c := ⟨_, rfl⟩
  rw [← hR] at hRpos ⊢
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = f z + ε := ⟨_, rfl⟩
  have hare : a.re = (f z).re + ε := by simp [ha]
  have hapos : 0 < a.re := by rw [hare]; linarith [hre z hz]
  have hopen : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = fun w => f w + ε := ⟨_, rfl⟩
  have hFre : ∀ w : ℂ, c < w.re → 0 < (F w).re := by
    intro w hw
    have h1 := hre w hw
    have h2 : (F w).re = (f w).re + ε := by simp [hFdef]
    rw [h2]; linarith
  have hFd : ∀ w : ℂ, c < w.re → DifferentiableAt ℂ F w := by
    intro w hw
    rw [hFdef]
    exact (hf.differentiableAt (hopen.mem_nhds hw)).add_const _
  have hF0 : F (cay z R 0) = a := by rw [cay_zero, ha, hFdef]
  have hd_F : HasDerivAt F (deriv f z) z := by
    rw [hFdef]
    exact ((hf.differentiableAt (hopen.mem_nhds hz)).hasDerivAt).add_const _
  have hcre : ∀ ζ : ℂ, ‖ζ‖ < 1 → c < (cay z R ζ).re := by
    intro ζ hζ
    rw [hR]
    exact cay_re_gt hz hζ
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = phi a ∘ (F ∘ cay z R) := ⟨_, rfl⟩
  have hh0 : h 0 = 0 := by
    rw [hh, Function.comp_apply, Function.comp_apply, hF0]
    simp [phi]
  -- mapping property
  have hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (h 0) 1) := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    rw [hh0, mem_closedBall_zero_iff, hh]
    exact (norm_cayley_lt_one (hFre _ (hcre ζ hζ')) hapos).le
  -- differentiability
  have hdiff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have h1 := hcre ζ hζ'
    rw [hh]
    exact ((differentiableAt_phi (hFre _ h1).le hapos).comp ζ
      ((hFd _ h1).comp ζ (differentiableAt_cay z R hζ'))).differentiableWithinAt
  have hschwarz : ‖deriv h 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hdiff hmaps one_pos
  -- derivative at 0
  have hd_Fc : HasDerivAt (F ∘ cay z R) (deriv f z * (2 * (R : ℂ))) 0 :=
    HasDerivAt.comp_of_eq (h₂ := F) (h := cay z R) 0 hd_F (hasDerivAt_cay_zero z R)
      (cay_zero z R).symm
  have hd_h : HasDerivAt h (1 / (a + conj a) * (deriv f z * (2 * (R : ℂ)))) 0 := by
    rw [hh]
    exact HasDerivAt.comp_of_eq (h₂ := phi a) (h := F ∘ cay z R) 0 (hasDerivAt_phi hapos) hd_Fc
      hF0.symm
  rw [hd_h.deriv, norm_mul, norm_div, norm_one, norm_add_conj hapos, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hRpos.le, Complex.norm_ofNat] at hschwarz
  have h2a : 0 < 2 * a.re := by linarith
  rw [one_div, inv_mul_le_iff₀ h2a] at hschwarz
  rw [← hare]
  linarith

/-- **Schwarz–Pick on a half-plane** (closed version): if `f` is holomorphic on `{c < re z}` and
`0 ≤ re f` there, then `‖f' z‖ ≤ re (f z) / (re z - c)`. -/
theorem norm_deriv_le_of_re_nonneg {f : ℂ → ℂ} {c : ℝ}
    (hf : DifferentiableOn ℂ f {z | c < z.re}) (hre : ∀ z : ℂ, c < z.re → 0 ≤ (f z).re)
    {z : ℂ} (hz : c < z.re) : ‖deriv f z‖ ≤ (f z).re / (z.re - c) := by
  rw [le_div_iff₀ (sub_pos.mpr hz)]
  exact le_of_forall_pos_le_add fun ε hε => norm_deriv_mul_le_add hf hre hz hε

end CMClassNumber.SchwarzPickA
