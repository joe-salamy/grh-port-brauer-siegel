module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# Real-variable facts about the Dedekind zeta function on `x > 1`
-/

noncomputable section
open NumberField
open scoped ComplexOrder

namespace CMClassNumber
variable (K : Type) [Field K] [NumberField K]

/-- The Dirichlet coefficients of `ζ_K`: the number of integral ideals of norm `n`. -/
def zetaCoeff (n : ℕ) : ℂ := (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)

theorem dedekindZeta_eq_LSeries (s : ℂ) : dedekindZeta K s = LSeries (zetaCoeff K) s := rfl

theorem zetaCoeff_nonneg : 0 ≤ zetaCoeff K := fun _ => Nat.cast_nonneg (α := ℂ) _

theorem zetaCoeff_one : zetaCoeff K 1 = 1 := by
  have h : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨⊤, by simp⟩⟩⟩
    rw [Ideal.absNorm_eq_one_iff.mp I.2, Ideal.absNorm_eq_one_iff.mp J.2]
  rw [zetaCoeff, h, Nat.cast_one]

theorem zetaCoeff_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (zetaCoeff K) s :=
  DedekindZetaZeroFree.Odlyzko.lSeriesSummable_idealNormCount K hs

theorem abscissa_zetaCoeff_le_one : LSeries.abscissaOfAbsConv (zetaCoeff K) ≤ 1 := by
  have := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (f := zetaCoeff K) (x := 1)
    (fun y hy => zetaCoeff_summable K (by simpa using hy))
  simpa using this

theorem abscissa_zetaCoeff_lt {x : ℝ} (hx : 1 < x) :
    LSeries.abscissaOfAbsConv (zetaCoeff K) < x :=
  (abscissa_zetaCoeff_le_one K).trans_lt (by exact_mod_cast hx)

theorem hasSum_term_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (zetaCoeff K) s) (dedekindZeta K s) :=
  (zetaCoeff_summable K hs).LSeriesHasSum

theorem term_zetaCoeff_one (s : ℂ) : LSeries.term (zetaCoeff K) s 1 = 1 := by
  simp [LSeries.term_of_ne_zero, zetaCoeff_one]

theorem dedekindZeta_ofReal {x : ℝ} (hx : 1 < x) : dedekindZeta K (x : ℂ) = (zetaR K x : ℂ) := by
  have h : 0 < dedekindZeta K (x : ℂ) :=
    LSeries.positive (zetaCoeff_nonneg K) (by simp [zetaCoeff_one]) (abscissa_zetaCoeff_lt K hx)
  have him := (Complex.pos_iff.mp h).2
  apply Complex.ext
  · simp [zetaR]
  · simpa using him.symm

theorem hasSum_norm_term_aux (s : ℂ) (n : ℕ) :
    ‖LSeries.term (zetaCoeff K) s n‖ = (LSeries.term (zetaCoeff K) (s.re : ℂ) n).re := by
  have hnn : 0 ≤ LSeries.term (zetaCoeff K) (s.re : ℂ) n :=
    LSeries.term_nonneg (zetaCoeff_nonneg K n) s.re
  have e1 : ‖LSeries.term (zetaCoeff K) s n‖ = ‖LSeries.term (zetaCoeff K) (s.re : ℂ) n‖ := by
    simp [LSeries.norm_term_eq]
  rw [e1]
  have e2 := Complex.norm_of_nonneg' hnn
  have := congrArg Complex.re e2
  simpa using this

/-- The series of norms of the terms of `ζ_K(s)` sums to `ζ_K(Re s)`. -/
theorem hasSum_norm_term {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => ‖LSeries.term (zetaCoeff K) s n‖) (zetaR K s.re) := by
  have h1 : HasSum (LSeries.term (zetaCoeff K) (s.re : ℂ)) (dedekindZeta K (s.re : ℂ)) :=
    hasSum_term_dedekindZeta K (by simpa using hs)
  have h2 := Complex.hasSum_re h1
  have key : (fun n => ‖LSeries.term (zetaCoeff K) s n‖) =
      fun n => (LSeries.term (zetaCoeff K) (s.re : ℂ) n).re := by
    funext n
    exact hasSum_norm_term_aux K s n
  rw [key]
  exact h2

theorem one_le_zetaR {x : ℝ} (hx : 1 < x) : 1 ≤ zetaR K x := by
  have h := hasSum_norm_term K (s := (x : ℂ)) (by simpa using hx)
  rw [Complex.ofReal_re] at h
  have h1 : ‖LSeries.term (zetaCoeff K) (x : ℂ) 1‖ ≤ zetaR K x :=
    le_hasSum h 1 (fun j _ => norm_nonneg _)
  rwa [term_zetaCoeff_one, norm_one] at h1

theorem zetaR_pos {x : ℝ} (hx : 1 < x) : 0 < zetaR K x := zero_lt_one.trans_le (one_le_zetaR K hx)

theorem zetaR_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (zetaR K) (-(LSeries (LSeries.logMul (zetaCoeff K)) (x : ℂ)).re) x := by
  have h : HasDerivAt (LSeries (zetaCoeff K)) (-LSeries (LSeries.logMul (zetaCoeff K)) (x : ℂ)) (x : ℂ) :=
    LSeries_hasDerivAt (by simpa using abscissa_zetaCoeff_lt K hx)
  exact h.real_of_complex

theorem zetaR_differentiableAt {x : ℝ} (hx : 1 < x) : DifferentiableAt ℝ (zetaR K) x :=
  (zetaR_hasDerivAt K hx).differentiableAt

theorem deriv_zetaR_nonpos {x : ℝ} (hx : 1 < x) : deriv (zetaR K) x ≤ 0 := by
  rw [(zetaR_hasDerivAt K hx).deriv]
  have h := LSeries.iteratedDeriv_alternating (zetaCoeff_nonneg K) (abscissa_zetaCoeff_lt K hx) 1
  rw [iteratedDeriv_one, LSeries_deriv (by simpa using abscissa_zetaCoeff_lt K hx)] at h
  have := (Complex.nonneg_iff.mp h).1
  simp at this
  linarith

theorem Z_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ Z K x := by
  unfold Z
  rw [neg_nonneg]
  exact div_nonpos_of_nonpos_of_nonneg (deriv_zetaR_nonpos K hx) (zetaR_pos K hx).le

theorem zetaR_antitoneOn : AntitoneOn (zetaR K) (Set.Ioi 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 1)
    (fun x hx => (zetaR_differentiableAt K hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ioi] at hx
    exact (zetaR_differentiableAt K hx).differentiableWithinAt
  · rw [interior_Ioi] at hx
    exact deriv_zetaR_nonpos K hx

theorem norm_dedekindZeta_sub_one_le {s : ℂ} (hs : 1 < s.re) :
    ‖dedekindZeta K s - 1‖ ≤ zetaR K s.re - 1 := by
  have h1 := (hasSum_term_dedekindZeta K hs).update 1 0
  have h2 := (hasSum_norm_term K hs).update 1 0
  rw [term_zetaCoeff_one] at h1
  rw [term_zetaCoeff_one, norm_one] at h2
  have h := h1.norm_le_of_bounded h2 (fun n => ?_)
  · have e1 : (0 : ℂ) - 1 + dedekindZeta K s = dedekindZeta K s - 1 := by ring
    have e2 : (0 : ℝ) - 1 + zetaR K s.re = zetaR K s.re - 1 := by ring
    rwa [e1, e2] at h
  · by_cases hn : n = 1
    · subst hn; simp
    · simp [Function.update_of_ne hn]

theorem tendsto_zetaR_atTop : Filter.Tendsto (zetaR K) Filter.atTop (nhds 1) := by
  have h := LSeries.tendsto_atTop (f := zetaCoeff K)
    ((abscissa_zetaCoeff_le_one K).trans_lt (EReal.coe_lt_top 1))
  have h2 := (Complex.continuous_re.tendsto _).comp h
  rw [zetaCoeff_one, Complex.one_re] at h2
  exact h2

end CMClassNumber
