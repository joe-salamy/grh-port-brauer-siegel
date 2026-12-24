module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# Basic properties of the entire completed zeta function `xi K`
-/

noncomputable section
open NumberField

namespace CMClassNumber

variable (K : Type) [Field K] [NumberField K]

theorem thetaPair_k : (thetaPair K).k = 1 := rfl

theorem thetaPair_ε : (thetaPair K).ε = 1 := rfl

theorem thetaPair_g₀ : (thetaPair K).g₀ = (thetaPair K).f₀ := rfl

theorem thetaPair_g : (thetaPair K).g = (thetaPair K).f :=
  DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K

theorem thetaPair_f₀ : (thetaPair K).f₀ =
    (DedekindZetaZeroFree.AbelianQuotient.Theta.alpha K : ℂ) *
      (Fintype.card (ClassGroup (𝓞 K)) : ℂ) := rfl

theorem differentiable_xi : Differentiable ℂ (xi K) :=
  DedekindZetaZeroFree.Hecke.poleCleared_differentiable (thetaPair K) (thetaPair_k K)

/-- Off the two points `0, 1`, `xi = s (s-1) Λ`. -/
theorem xi_eq_mul_Λ {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi K s = s * (s - 1) * (thetaPair K).Λ s :=
  DedekindZetaZeroFree.Hecke.poleCleared_eq (thetaPair K) (thetaPair_k K) s h0 h1

theorem thetaPair_Λ_one_sub {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (thetaPair K).Λ s = (thetaPair K).Λ (1 - s) :=
  DedekindZetaZeroFree.Hecke.weakFEPair_selfDual_reflection (thetaPair K) (thetaPair_k K)
    (thetaPair_g K) (thetaPair_g₀ K) (thetaPair_ε K) s h0 h1

theorem xi_zero_eq : xi K 0 = (thetaPair K).f₀ := by
  simp [xi, DedekindZetaZeroFree.Hecke.poleCleared]

theorem xi_one_eq : xi K 1 = (thetaPair K).f₀ := by
  simp [xi, DedekindZetaZeroFree.Hecke.poleCleared, thetaPair_ε K, thetaPair_g₀ K]

theorem xi_one_sub (s : ℂ) : xi K (1 - s) = xi K s := by
  by_cases h0 : s = 0
  · subst h0; rw [sub_zero, xi_one_eq, xi_zero_eq]
  by_cases h1 : s = 1
  · subst h1; rw [sub_self, xi_one_eq, xi_zero_eq]
  have h0' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1' : (1 - s) ≠ 1 := by
    intro h; apply h0; linear_combination -h
  rw [xi_eq_mul_Λ K h0' h1', xi_eq_mul_Λ K h0 h1, ← thetaPair_Λ_one_sub K h0 h1]
  ring

/-- For `Re s > 1`, the completed function of the theta pair is the completed Dedekind zeta. -/
theorem thetaPair_Λ_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (thetaPair K).Λ s =
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s := by
  have a := ((thetaPair K).hasMellin (show (thetaPair K).k < s.re from hs)).2
  have b := (DedekindZetaZeroFree.AbelianQuotient.Theta.hasMellin_mixedThetaPair K hs).2
  exact a.symm.trans b

theorem xi_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    xi K s = s * (s - 1) *
      (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s) := by
  have h0 : s ≠ 0 := by
    rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by
    rintro rfl; norm_num at hs
  rw [xi_eq_mul_Λ K h0 h1, thetaPair_Λ_eq_of_one_lt_re K hs]

theorem xi_one : xi K 1 = (xiOne K : ℂ) := by
  rw [xi_one_eq, thetaPair_f₀]
  simp only [xiOne, DedekindZetaZeroFree.AbelianQuotient.Theta.alpha, classNumber]
  push_cast
  rfl

theorem xiR_one : xiR K 1 = xiOne K := by
  simp [xiR, xi_one]

theorem xiOne_pos : 0 < xiOne K :=
  mul_pos (div_pos (mul_pos (pow_pos two_pos _) (Units.regulator_pos K))
    (Nat.cast_pos.mpr (Units.torsionOrder_pos K))) (Nat.cast_pos.mpr (classNumber_pos K))

theorem xi_growth : ∃ C c : ℝ, c < 2 ∧ ∀ s : ℂ, ‖xi K s‖ ≤ Real.exp (C * (1 + ‖s‖ ^ c)) := by
  obtain ⟨hp, A, B, hA, hB, htail⟩ :=
    DedekindZetaZeroFree.Hecke.mixedThetaPair_exponential_tail K
  obtain ⟨C, hC⟩ := DedekindZetaZeroFree.Hecke.WeakFEPair.orderOneBound_poleClear
    (thetaPair K) (thetaPair_k K)
    ⟨A, B, 2 / (Module.finrank ℚ K : ℝ), hA.le, hB, hp, fun t ht => htail t ht⟩
    (xi K) (fun s => rfl) (1 / 2) (by norm_num)
  refine ⟨max (Real.log (max C 1)) 1, 3 / 2, by norm_num, fun s => ?_⟩
  have hx : (0 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg s) _
  have hC1 : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 := hC s
  have h2 : Real.rpow ‖s‖ (1 + 1 / 2) = ‖s‖ ^ (3 / 2 : ℝ) := by
    show ‖s‖ ^ ((1 : ℝ) + 1 / 2) = _
    norm_num
  rw [h2] at h1
  calc ‖xi K s‖ ≤ C * Real.exp (‖s‖ ^ (3 / 2 : ℝ)) := h1
    _ ≤ max C 1 * Real.exp (‖s‖ ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ = Real.exp (Real.log (max C 1) + ‖s‖ ^ (3 / 2 : ℝ)) := by
        rw [Real.exp_add, Real.exp_log hC1]
    _ ≤ Real.exp (max (Real.log (max C 1)) 1 * (1 + ‖s‖ ^ (3 / 2 : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have ha : Real.log (max C 1) ≤ max (Real.log (max C 1)) 1 := le_max_left _ _
        have hb : (1 : ℝ) ≤ max (Real.log (max C 1)) 1 := le_max_right _ _
        nlinarith

end CMClassNumber
