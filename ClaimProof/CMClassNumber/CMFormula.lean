module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# Class number formula bookkeeping for CM fields

For a CM field `K` with maximal real subfield `F = K⁺` and `N = [F : ℚ]`:
`hMinus K = Q · w_K · 2^{-N} · xiOne K / xiOne F` with `Q = indexRealUnits K ∈ {1, 2}`, hence
`log hMinus K ≥ log 2 - N log 2 + log xiOne K - log xiOne F`.
-/

noncomputable section
open NumberField

namespace CMClassNumber

set_option linter.unusedSectionVars false

set_option backward.isDefEq.respectTransparency false in
/-- A number field with a real place has only the roots of unity `±1`. -/
private theorem torsion_eq_one_or_neg_one_of_nrRealPlaces_pos {F : Type*} [Field F] [NumberField F]
    (h : 0 < InfinitePlace.nrRealPlaces F) (x : Units.torsion F) :
    (x : (𝓞 F)ˣ) = 1 ∨ (x : (𝓞 F)ˣ) = -1 := by
  by_cases! hc : 2 < orderOf (x : (𝓞 F)ˣ)
  · rw [← orderOf_units, ← orderOf_submonoid] at hc
    linarith [NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc
      (_root_.IsPrimitiveRoot.orderOf (x.1 : F))]
  · interval_cases hi : orderOf (x : (𝓞 F)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, ← Units.val_inj, Units.val_neg, Units.val_one, hi]

/-- A number field with a real place has exactly two roots of unity. -/
theorem torsionOrder_eq_two_of_nrRealPlaces_pos {F : Type*} [Field F] [NumberField F]
    (h : 0 < InfinitePlace.nrRealPlaces F) : Units.torsionOrder F = 2 := by
  classical
  let := Fintype.ofFinite (Units.torsion F)
  rw [Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, _root_.neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact torsion_eq_one_or_neg_one_of_nrRealPlaces_pos h x

/-- A totally real number field has exactly two roots of unity. -/
theorem torsionOrder_eq_two_of_isTotallyReal (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] : Units.torsionOrder F = 2 := by
  apply torsionOrder_eq_two_of_nrRealPlaces_pos
  rw [← IsTotallyReal.finrank]
  exact Module.finrank_pos

/-- `xiOne K > 0` for every number field. -/
theorem xiOne_pos_of_numberField (K : Type) [Field K] [NumberField K] : 0 < xiOne K := by
  unfold xiOne
  have h1 := Units.regulator_pos K
  have h2 : (0 : ℝ) < Units.torsionOrder K := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  have h3 : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
  positivity

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

/-- Instance-free form of Mathlib's instance: `K⁺` is totally real. -/
theorem isTotallyReal_maximalRealSubfield : IsTotallyReal (maximalRealSubfield K) :=
  inferInstance

theorem nrRealPlaces_cm : InfinitePlace.nrRealPlaces K = 0 :=
  IsTotallyComplex.nrRealPlaces_eq_zero K

theorem nrRealPlaces_maximalRealSubfield :
    InfinitePlace.nrRealPlaces (maximalRealSubfield K) =
      Module.finrank ℚ (maximalRealSubfield K) :=
  (IsTotallyReal.finrank (maximalRealSubfield K)).symm

theorem nrComplexPlaces_maximalRealSubfield :
    InfinitePlace.nrComplexPlaces (maximalRealSubfield K) = 0 :=
  IsTotallyReal.nrComplexPlaces_eq_zero (maximalRealSubfield K)

theorem nrComplexPlaces_cm :
    InfinitePlace.nrComplexPlaces K = Module.finrank ℚ (maximalRealSubfield K) := by
  have h := IsCMField.card_infinitePlace_eq_card_infinitePlace K
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_cm K,
    nrComplexPlaces_maximalRealSubfield K, nrRealPlaces_maximalRealSubfield K] at h
  omega

/-- The maximal real subfield of a CM field has exactly two roots of unity. -/
theorem torsionOrder_maximalRealSubfield : Units.torsionOrder (maximalRealSubfield K) = 2 :=
  torsionOrder_eq_two_of_isTotallyReal (maximalRealSubfield K)

/-- `rank (𝓞 K)ˣ + 1 = [K⁺ : ℚ]` for a CM field. -/
theorem units_rank_cm_add_one :
    Units.rank K + 1 = Module.finrank ℚ (maximalRealSubfield K) := by
  have hpos : 0 < Module.finrank ℚ (maximalRealSubfield K) := Module.finrank_pos
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_cm K,
    nrComplexPlaces_cm K]
  omega

/-- `Q · w_K ≥ 2`. -/
theorem two_le_indexRealUnits_mul_torsionOrder :
    (2 : ℝ) ≤ (IsCMField.indexRealUnits K : ℝ) * (Units.torsionOrder K : ℝ) := by
  have hw : 2 ≤ Units.torsionOrder K :=
    Nat.le_of_dvd (Units.torsionOrder_pos K) (even_iff_two_dvd.mp (Units.even_torsionOrder K))
  have hQ : 1 ≤ IsCMField.indexRealUnits K := by
    rcases IsCMField.indexRealUnits_eq_one_or_two K with h | h <;> omega
  have : 2 ≤ IsCMField.indexRealUnits K * Units.torsionOrder K := by nlinarith
  exact_mod_cast this

theorem hMinus_pos : 0 < hMinus K := by
  unfold hMinus
  have h1 : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
  have h2 : (0 : ℝ) < classNumber (maximalRealSubfield K) :=
    Nat.cast_pos.mpr (classNumber_pos _)
  positivity

theorem hMinus_le_classNumber : hMinus K ≤ (classNumber K : ℝ) := by
  unfold hMinus
  have h2 : (1 : ℝ) ≤ classNumber (maximalRealSubfield K) := by
    exact_mod_cast classNumber_pos (maximalRealSubfield K)
  exact div_le_self (Nat.cast_nonneg _) h2

/-- The real-number identity behind `hMinus_eq`. -/
private theorem hMinus_alg (N r : ℕ) (hr : r + 1 = N) (RK RF hK hF w Q : ℝ)
    (_hRK : 0 < RK) (hRF : 0 < RF) (hhF : 0 < hF) (hw : 0 < w) (hQ : 0 < Q)
    (hR : RK / RF = 2 ^ r * Q⁻¹) :
    hK / hF = Q * w / 2 ^ N *
      ((2 ^ (0 + N) * RK / w * hK) / (2 ^ (N + 0) * RF / 2 * hF)) := by
  have hRK' : RK = 2 ^ r * Q⁻¹ * RF := by
    rw [div_eq_iff hRF.ne'] at hR
    exact hR
  subst hr
  rw [hRK', zero_add, add_zero, pow_succ]
  field_simp

theorem hMinus_eq :
    hMinus K = ((IsCMField.indexRealUnits K : ℝ) * (Units.torsionOrder K : ℝ)) /
      2 ^ Module.finrank ℚ (maximalRealSubfield K) * (xiOne K / xiOne (maximalRealSubfield K)) := by
  have hQ : (0 : ℝ) < IsCMField.indexRealUnits K := by
    have : 1 ≤ IsCMField.indexRealUnits K := by
      rcases IsCMField.indexRealUnits_eq_one_or_two K with h | h <;> omega
    exact_mod_cast this
  have hK : xiOne K = 2 ^ (0 + Module.finrank ℚ (maximalRealSubfield K)) * Units.regulator K /
      Units.torsionOrder K * classNumber K := by
    unfold xiOne
    rw [nrRealPlaces_cm K, nrComplexPlaces_cm K]
  have hF : xiOne (maximalRealSubfield K) =
      2 ^ (Module.finrank ℚ (maximalRealSubfield K) + 0) *
        Units.regulator (maximalRealSubfield K) / 2 * classNumber (maximalRealSubfield K) := by
    unfold xiOne
    rw [nrRealPlaces_maximalRealSubfield K, nrComplexPlaces_maximalRealSubfield K,
      torsionOrder_maximalRealSubfield K]
    norm_num
  rw [hK, hF]
  unfold hMinus
  exact hMinus_alg _ _ (units_rank_cm_add_one K) _ _ _ _ _ _ (Units.regulator_pos K)
    (Units.regulator_pos _) (Nat.cast_pos.mpr (classNumber_pos _))
    (Nat.cast_pos.mpr (Units.torsionOrder_pos K)) hQ
    (IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv K)

theorem log_hMinus_ge :
    Real.log 2 - (Module.finrank ℚ (maximalRealSubfield K) : ℝ) * Real.log 2 +
      Real.log (xiOne K) - Real.log (xiOne (maximalRealSubfield K)) ≤ Real.log (hMinus K) := by
  have h2 := two_le_indexRealUnits_mul_torsionOrder K
  have hx := xiOne_pos_of_numberField K
  have hy := xiOne_pos_of_numberField (maximalRealSubfield K)
  have hlog : Real.log 2 ≤
      Real.log ((IsCMField.indexRealUnits K : ℝ) * (Units.torsionOrder K : ℝ)) :=
    Real.log_le_log (by norm_num) h2
  rw [hMinus_eq, Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div hx.ne' hy.ne', Real.log_pow]
  linarith

end CMClassNumber

