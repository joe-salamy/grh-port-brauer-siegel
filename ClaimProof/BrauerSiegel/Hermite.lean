module

/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
public import ClaimProof.BrauerSiegel.Defs

@[expose] public section

/-!
# Hermite: a family of pairwise non-isomorphic number fields has genus tending to infinity

Tsfasman–Vlăduţ call a *family* a sequence of pairwise non-isomorphic global fields. For number
fields, Hermite's theorem (`NumberField.finite_of_discr_bdd`) then forces `|d_K| → ∞`, i.e.
`g_K → ∞`, which is the hypothesis `IsAsymptoticallyExact.genus_tendsto` of this project.
-/

noncomputable section
open NumberField Filter Topology

namespace BrauerSiegel

variable {K : ℕ → Type} [∀ j, Field (K j)] [∀ j, NumberField (K j)]

/-- **Hermite's theorem** for a sequence of pairwise non-isomorphic number fields: only finitely
many members have `|d_K| ≤ N`. -/
theorem finite_setOf_abs_discr_le (hK : Pairwise fun i j => IsEmpty (K i ≃+* K j)) (N : ℕ) :
    {j : ℕ | |discr (K j)| ≤ (N : ℤ)}.Finite := by
  let A := AlgebraicClosure ℚ
  let φ : ∀ j, K j →ₐ[ℚ] A := fun j => IsAlgClosed.lift
  let e : ∀ j, K j ≃ₐ[ℚ] (φ j).fieldRange := fun j => AlgEquiv.ofInjectiveField (φ j)
  have hfd : ∀ j, FiniteDimensional ℚ (φ j).fieldRange := fun j =>
    (e j).toLinearEquiv.finiteDimensional
  let E : ℕ → {F : IntermediateField ℚ A // FiniteDimensional ℚ F} := fun j =>
    ⟨(φ j).fieldRange, hfd j⟩
  have hE : Function.Injective E := by
    intro i j hij
    by_contra hne
    have h1 : (φ i).fieldRange = (φ j).fieldRange := congrArg Subtype.val hij
    exact (hK hne).false
      (((e i).trans ((IntermediateField.equivOfEq h1).trans (e j).symm)).toRingEquiv)
  have hfin := NumberField.finite_of_discr_bdd A N
  refine (hfin.preimage hE.injOn).subset ?_
  intro j hj
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hj ⊢
  have : NumberField (φ j).fieldRange := @NumberField.mk _ _ inferInstance (hfd j)
  have hd : discr (K j) = discr (φ j).fieldRange := NumberField.discr_eq_discr_of_algEquiv (K j) (e j)
  rw [hd] at hj
  exact hj

/-- For pairwise non-isomorphic number fields, `|d_K| → ∞`. -/
theorem tendsto_abs_discr_atTop_of_pairwise_not_iso
    (hK : Pairwise fun i j => IsEmpty (K i ≃+* K j)) :
    Tendsto (fun j => |discr (K j)|) atTop atTop := by
  rw [← Nat.cofinite_eq_atTop]
  refine tendsto_atTop.mpr fun b => ?_
  rw [Filter.eventually_cofinite]
  refine (finite_setOf_abs_discr_le hK b.toNat).subset fun j hj => ?_
  simp only [Set.mem_ofPred_eq, not_le] at hj ⊢
  exact hj.le.trans (Int.self_le_toNat b)

/-- A family of pairwise non-isomorphic number fields (a "family" in the sense of
Tsfasman–Vlăduţ) has genus tending to infinity. -/
theorem tendsto_genus_atTop_of_pairwise_not_iso
    {K : ℕ → Type} [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    (hK : Pairwise fun i j => IsEmpty (K i ≃+* K j)) :
    Tendsto (fun j => genus (K j)) atTop atTop := by
  have h1 := tendsto_abs_discr_atTop_of_pairwise_not_iso hK
  have h2 : Tendsto (fun j => ((|discr (K j)| : ℤ) : ℝ)) atTop atTop :=
    tendsto_intCast_atTop_atTop.comp h1
  have h3 : Tendsto (fun j => Real.log ((|discr (K j)| : ℤ) : ℝ) / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp h2).atTop_div_const (by norm_num)
  refine h3.congr fun j => ?_
  rw [genus_eq, Int.cast_abs]

end BrauerSiegel
