module

public import ClaimProof.CMClassNumber.ERH

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs
public import ClaimProof.CMClassNumber.XiBasic
public import ClaimProof.CMClassNumber.BridgeUncond

@[expose] public section

/-!
# Bridge: upstream pole-removed zeta zetaStar versus dedekindZeta and xi
-/

noncomputable section
open NumberField

namespace CMClassNumber

variable (K : Type) [Field K] [NumberField K]

theorem differentiable_zetaStar : Differentiable ℂ (zetaStar K) :=
  New.differentiable_entireRayHeckeL K _

/-- `zetaStar K s = (s - 1) ζ_K(s)` for `Re s > 1`. (Unconditional: see
`BridgeUncond.zetaStar_eq_of_one_lt_re'`; the unused hypothesis is kept for the callers.) -/
theorem zetaStar_eq_of_one_lt_re (_hK : ZetaGRH K) {s : ℂ} (hs : 1 < s.re) :
    zetaStar K s = (s - 1) * dedekindZeta K s :=
  zetaStar_eq_of_one_lt_re' K hs

open DedekindZetaZeroFree.AbelianQuotient in
theorem zetaGammaFactor_ne_zero {s : ℂ} (hs : 0 < s.re) : zetaGammaFactor K s ≠ 0 := by
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  have hGℝ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hGℂ : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num [Real.pi_ne_zero]))))
      (Complex.Gamma_ne_zero_of_re_pos hs)
  unfold zetaGammaFactor
  exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hc)) (pow_ne_zero _ hGℝ))
    (pow_ne_zero _ hGℂ)

open DedekindZetaZeroFree.AbelianQuotient in
theorem differentiableAt_zetaGammaFactor {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (zetaGammaFactor K) s := by
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  have hGℝ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hGℂ : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num [Real.pi_ne_zero]))))
      (Complex.Gamma_ne_zero_of_re_pos hs)
  have dℝ : DifferentiableAt ℂ Complex.Gammaℝ s := by
    have h := (Complex.differentiable_Gammaℝ_inv s).inv (inv_ne_zero hGℝ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp
  have dℂ : DifferentiableAt ℂ Complex.Gammaℂ s := by
    have h := (Complex.differentiable_Gammaℂ_inv s).inv (inv_ne_zero hGℂ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp
  unfold zetaGammaFactor
  exact ((((differentiableAt_id.div_const 2).const_cpow (Or.inl hc))).mul (dℝ.pow _)).mul
    (dℂ.pow _)

/-- Hypothesis-parametrized form of xi_eq_zetaStar (needs only the two xi facts). -/
theorem xi_eq_zetaStar_of (hdiff : Differentiable ℂ (xi K))
    (hxi : ∀ s : ℂ, 1 < s.re → xi K s = s * (s - 1) *
      (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s))
    (hK : ZetaGRH K) {s : ℂ} (hs : 0 < s.re) :
    xi K s = s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * zetaStar K s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (xi K) {z : ℂ | 0 < z.re} := fun z _ => hdiff.analyticAt z
  have hg : AnalyticOnNhd ℂ
      (fun z : ℂ => z * DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K z * zetaStar K z)
      {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    exact ((differentiableAt_id.mul (differentiableAt_zetaGammaFactor K hz)).mul
      (differentiable_zetaStar K z)).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : xi K =ᶠ[nhds (2 : ℂ)]
      (fun z : ℂ => z * DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K z * zetaStar K z) := by
    have h_open : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [h_open] with z hz
    rw [hxi z hz, zetaStar_eq_of_one_lt_re K hK hz]
    ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected h2 hev hs

/-- Hypothesis-parametrized form of xi_ne_zero. -/
theorem xi_ne_zero_of (hdiff : Differentiable ℂ (xi K))
    (hxi : ∀ s : ℂ, 1 < s.re → xi K s = s * (s - 1) *
      (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s))
    (hK : ZetaGRH K) {s : ℂ} (hs : 1 / 2 < s.re) : xi K s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  rw [xi_eq_zetaStar_of K hdiff hxi hK hs0]
  have hs' : s ≠ 0 := by
    rintro rfl
    simp at hs0
  exact mul_ne_zero (mul_ne_zero hs' (zetaGammaFactor_ne_zero K hs0)) (hK s hs)

theorem xi_eq_zetaStar (hK : ZetaGRH K) {s : ℂ} (hs : 0 < s.re) :
    xi K s = s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * zetaStar K s :=
  xi_eq_zetaStar_of K (differentiable_xi K) (fun _ h => xi_eq_of_one_lt_re K h) hK hs

theorem xi_ne_zero (hK : ZetaGRH K) {s : ℂ} (hs : 1 / 2 < s.re) : xi K s ≠ 0 :=
  xi_ne_zero_of K (differentiable_xi K) (fun _ h => xi_eq_of_one_lt_re K h) hK hs

theorem zetaGRH_of_isTotallyReal [IsTotallyReal K] : ZetaGRH K :=
  fun _ hρ => LiteratureERH.totallyReal_poleRemovedZeta K hρ

theorem zetaGRH_of_isCMField [IsCMField K] : ZetaGRH K :=
  fun _ hρ => LiteratureERH.cm_poleRemovedZeta K hρ

end CMClassNumber
