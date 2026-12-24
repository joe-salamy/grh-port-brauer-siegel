module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.

The three private theorems `bridge_gammaReciprocal_differentiable`, `bridge_gammaReciprocal_zero`
and `bridge_gammaReciprocal_mul_factor` below are adapted from the theorems
`zetaGammaReciprocal_differentiable`, `zetaGammaReciprocal_zero` and
`zetaGammaReciprocal_mul_factor` of AxiomMath/DedekindZetaZeroFree
(https://github.com/AxiomMath/DedekindZetaZeroFree,
`DedekindZetaZeroFree/LFunctions/Dedekind/ReciprocalGammaFactor.lean`, commit
15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4, Apache License, Version 2.0). Changes (2026-11-29):
renamed and made private, docstrings added, `K` and its instances taken from section variables,
`open Complex` replaced by qualified names, one line rewrapped. The proofs are otherwise unchanged.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# Statement-fidelity bridge (unconditional)

Upstream states GRH for the "pole-removed Dedekind zeta function"
`New.entireRayHeckeL K (New.normRayClassChar K 1)`, which is defined by a choice (`0` if no
entire completion exists). Here we show, without any hypothesis or axiom, that this function
(our `zetaStar K`) really is the entire function equal to `(s - 1) ζ_K(s)` on `Re s > 1`,
and that its value at `1` is the residue of `ζ_K`.

The entire model is `ξ_K(s) · u(s)`, where `s · u(s) = 1 / (|d|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂})`.
-/

noncomputable section
open NumberField

namespace CMClassNumber

variable (K : Type) [Field K] [NumberField K]

open DedekindZetaZeroFree.AbelianQuotient in
/-- The reciprocal of the archimedean factor is entire. -/
private theorem bridge_gammaReciprocal_differentiable :
    Differentiable ℂ (zetaGammaReciprocal K) := by
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  unfold zetaGammaReciprocal
  refine Differentiable.mul (Differentiable.mul ?_ ?_) ?_
  · exact (differentiable_id.neg.div_const 2).const_cpow (Or.inl hc)
  · exact (Complex.differentiable_Gammaℝ_inv.pow _)
  · exact (Complex.differentiable_Gammaℂ_inv.pow _)

open DedekindZetaZeroFree.AbelianQuotient in
/-- The reciprocal of the archimedean factor vanishes at `0` (as `r₁ + r₂ ≥ 1`). -/
private theorem bridge_gammaReciprocal_zero : zetaGammaReciprocal K 0 = 0 := by
  have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  have hrank : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hGℝ : Complex.Gammaℝ 0 = 0 := by
    rw [Complex.Gammaℝ_eq_zero_iff]; exact ⟨0, by simp⟩
  have hGℂ : Complex.Gammaℂ 0 = 0 := by
    rw [Complex.Gammaℂ_def, (Complex.Gamma_eq_zero_iff 0).mpr ⟨0, by simp⟩, mul_zero]
  unfold zetaGammaReciprocal
  simp only [neg_zero, zero_div, Complex.cpow_zero, one_mul, hGℝ, hGℂ, inv_zero]
  rcases eq_or_ne (NumberField.InfinitePlace.nrRealPlaces K) 0 with h1 | h1
  · have h2 : NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 := by
      rw [h1] at hsum; omega
    rw [h1]
    simp only [pow_zero, one_mul]
    exact zero_pow h2
  · rw [zero_pow h1, zero_mul]

open DedekindZetaZeroFree.AbelianQuotient in
private theorem bridge_gammaReciprocal_mul_factor (s : ℂ) (hs : 1 < s.re) :
    zetaGammaReciprocal K s * zetaGammaFactor K s = 1 := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  have hGℝ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hGℂ : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
      (Complex.Gamma_ne_zero_of_re_pos hs0)
  have hc1 : ((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
      ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hc, show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
  have hℝ : (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
      Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℝ, one_pow]
  have hℂ : (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℂ, one_pow]
  unfold zetaGammaReciprocal zetaGammaFactor
  calc (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
        (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K) *
      (((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) *
        Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K)
      = (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
          ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2)) *
        ((Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
          Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K) *
        ((Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K) := by ring
    _ = 1 := by rw [hc1, hℝ, hℂ]; ring

/-- The explicit entire model of `(s - 1) ζ_K(s)`:
`ξ_K(s) · u(s)` with `s · u(s) = 1 / (|d|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂})`. -/
def zetaStarModel (s : ℂ) : ℂ :=
  xi K s * dslope (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K) 0 s

theorem differentiable_zetaStarModel : Differentiable ℂ (zetaStarModel K) := by
  have hu : Differentiable ℂ
      (dslope (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K) 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
      (bridge_gammaReciprocal_differentiable K).differentiableOn
  have hxi : Differentiable ℂ (xi K) :=
    DedekindZetaZeroFree.Hecke.poleCleared_differentiable (thetaPair K) rfl
  exact hxi.mul hu

theorem zetaStarModel_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaStarModel K s = (s - 1) * dedekindZeta K s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hk : (thetaPair K).k = 1 := rfl
  have hΛ : (thetaPair K).Λ s =
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s := by
    have h1 := ((thetaPair K).hasMellin (s := s) (by rw [hk]; exact hs)).2
    have h2 := (DedekindZetaZeroFree.AbelianQuotient.Theta.hasMellin_mixedThetaPair K hs).2
    exact h1.symm.trans h2
  have hxi : xi K s = s * (s - 1) * (thetaPair K).Λ s :=
    DedekindZetaZeroFree.Hecke.poleCleared_eq (thetaPair K) hk s hs0 hs1
  have hu : DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K s =
      s * dslope (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K) 0 s := by
    have h := sub_smul_dslope_of_zero (bridge_gammaReciprocal_zero K) s
    simpa using h.symm
  have hmul := bridge_gammaReciprocal_mul_factor K s hs
  unfold zetaStarModel
  rw [hxi, hΛ]
  calc s * (s - 1) * (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s *
        dedekindZeta K s) *
        dslope (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K) 0 s
      = (s - 1) * dedekindZeta K s *
        ((s * dslope (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K) 0 s) *
          DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s) := by ring
    _ = (s - 1) * dedekindZeta K s := by rw [← hu, hmul, mul_one]

/-- The norm ray-class character of the trivial Dirichlet character is principal. -/
theorem normRayClassChar_one_isPrincipal :
    (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)).IsPrincipal := by
  rw [New.normRayClassChar_isPrincipal_iff]
  intro I _ _
  exact MulChar.one_apply (isUnit_of_subsingleton _)

/-- The Dirichlet series of the trivial norm ray-class character is `ζ_K`. -/
theorem tsum_normRayClassChar_one {s : ℂ} (hs : 1 < s.re) :
    ∑' I : Ideal (𝓞 K), New.normRayClassChar K (1 : DirichletCharacter ℂ 1) I *
      (I.absNorm : ℂ) ^ (-s) = dedekindZeta K s := by
  rw [← (DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower K hs).tsum_eq]
  refine tsum_congr fun I => ?_
  by_cases hI : I = ⊥
  · subst hI
    simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
  · have h1 : (1 : DirichletCharacter ℂ 1) ((I.absNorm : ℕ) : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    rw [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower_of_ne_zero K s (by simpa using hI),
      New.normRayClassChar_apply, ite_eq_right hI, h1, one_mul]

theorem isEntireRayHeckeL_zetaStarModel :
    New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1))
      (zetaStarModel K) := by
  refine ⟨differentiable_zetaStarModel K, fun s hs => ?_⟩
  rw [ite_eq_left (normRayClassChar_one_isPrincipal K), tsum_normRayClassChar_one K hs,
    zetaStarModel_eq_of_one_lt_re K hs]

/-- Upstream's choice-defined function is the explicit entire model. -/
theorem zetaStar_eq_zetaStarModel : zetaStar K = zetaStarModel K :=
  New.entireRayHeckeL_eq_of_isEntireRayHeckeL (isEntireRayHeckeL_zetaStarModel K)

theorem isEntireRayHeckeL_zetaStar :
    New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) (zetaStar K) := by
  rw [zetaStar_eq_zetaStarModel]
  exact isEntireRayHeckeL_zetaStarModel K

theorem zetaStar_eq_of_one_lt_re' {s : ℂ} (hs : 1 < s.re) :
    zetaStar K s = (s - 1) * dedekindZeta K s := by
  rw [zetaStar_eq_zetaStarModel]
  exact zetaStarModel_eq_of_one_lt_re K hs

theorem zetaStar_one : zetaStar K 1 = (dedekindZeta_residue K : ℂ) := by
  have hcont : Continuous (zetaStar K) := (isEntireRayHeckeL_zetaStar K).1.continuous
  have h1 : Filter.Tendsto (fun x : ℝ => zetaStar K (x : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (zetaStar K 1)) := by
    have h : Filter.Tendsto (fun x : ℝ => zetaStar K (x : ℂ)) (nhds 1)
        (nhds (zetaStar K ((1 : ℝ) : ℂ))) :=
      (hcont.comp Complex.continuous_ofReal).tendsto (1 : ℝ)
    rw [Complex.ofReal_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun x : ℝ => zetaStar K (x : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (dedekindZeta_residue K : ℂ)) := by
    refine (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (zetaStar_eq_of_one_lt_re' K (by simpa using hx)).symm
  exact tendsto_nhds_unique h1 h2

end CMClassNumber
