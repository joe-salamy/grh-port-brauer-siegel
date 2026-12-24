module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs
public import ClaimProof.CMClassNumber.XiBasic
public import ClaimProof.CMClassNumber.ZetaReal

@[expose] public section

/-!
# The completed zeta function on the real line: reality, conjugation symmetry, explicit formulas for x > 1
-/

noncomputable section
open NumberField
open scoped ComplexConjugate

namespace CMClassNumber

/-! ### Archimedean factors at real arguments -/

theorem Gammaℝ_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.Gammaℝ (x : ℂ) = ((Real.exp (lgR x) : ℝ) : ℂ) := by
  have hG : 0 < Real.Gamma (x / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h1 : (-(x : ℂ) / 2) = ((-(x / 2) : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.Gammaℝ_def, lgR, Real.exp_add, Real.exp_log hG, h1, h2, Complex.Gamma_ofReal,
    ← Complex.ofReal_cpow Real.pi_pos.le, Real.rpow_def_of_pos Real.pi_pos,
    mul_comm (Real.log Real.pi)]
  push_cast
  rfl

theorem Gammaℂ_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.Gammaℂ (x : ℂ) = ((Real.exp (lgC x) : ℝ) : ℂ) := by
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
  have h2 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.Gammaℂ_def, lgC, Real.exp_add, Real.exp_sub, Real.exp_log hG,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), h1, h2, Complex.Gamma_ofReal,
    ← Complex.ofReal_cpow h2π.le, Real.rpow_def_of_pos h2π]
  have h3 : Real.exp (Real.log (2 * Real.pi) * -x) = (Real.exp (x * Real.log (2 * Real.pi)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h3]
  push_cast
  ring

variable (K : Type) [Field K] [NumberField K]

theorem discr_cpow_ofReal (x : ℝ) :
    (((|discr K| : ℤ) : ℂ) ^ ((x : ℂ) / 2)) = ((Real.exp (x * g K) : ℝ) : ℂ) := by
  have hd : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have h1 : (((|discr K| : ℤ) : ℂ)) = ((|(discr K : ℝ)| : ℝ) : ℂ) := by
    rw [← Complex.ofReal_intCast, Int.cast_abs]
  have h2 : ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow hd.le, Real.rpow_def_of_pos hd, g]
  congr 2
  ring

theorem zetaGammaFactor_ofReal {x : ℝ} (hx : 0 < x) :
    DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K (x : ℂ) =
      ((Real.exp (x * g K + (InfinitePlace.nrRealPlaces K : ℝ) * lgR x +
        (InfinitePlace.nrComplexPlaces K : ℝ) * lgC x) : ℝ) : ℂ) := by
  rw [DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor, discr_cpow_ofReal, Gammaℝ_ofReal hx,
    Gammaℂ_ofReal hx, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  push_cast
  rfl

/-! ### Derivatives of lgR, lgC -/

theorem hasDerivAt_lgC {x : ℝ} (hx : 0 < x) : HasDerivAt lgC (psiC x) x := by
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hdG : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma (fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)).hasDerivAt
  have h : HasDerivAt lgC (0 - 1 * Real.log (2 * Real.pi) + deriv Real.Gamma x / Real.Gamma x) x :=
    ((hasDerivAt_const x (Real.log 2)).sub
      ((hasDerivAt_id x).mul_const (Real.log (2 * Real.pi)))).add (hdG.log hG.ne')
  refine h.congr_deriv ?_
  rw [psiC, dg]
  ring

theorem hasDerivAt_lgR {x : ℝ} (hx : 0 < x) : HasDerivAt lgR (psiR x) x := by
  have hx2 : 0 < x / 2 := by positivity
  have hG : 0 < Real.Gamma (x / 2) := Real.Gamma_pos_of_pos hx2
  have hdG : HasDerivAt Real.Gamma (deriv Real.Gamma (x / 2)) (x / 2) :=
    (Real.differentiableAt_Gamma (fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)).hasDerivAt
  have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have hc : HasDerivAt (Real.Gamma ∘ fun y : ℝ => y / 2) (deriv Real.Gamma (x / 2) * (1 / 2)) x :=
    HasDerivAt.comp x hdG hhalf
  have h : HasDerivAt lgR (-(1 / 2) * Real.log Real.pi +
      deriv Real.Gamma (x / 2) * (1 / 2) / Real.Gamma (x / 2)) x :=
    ((hhalf.neg).mul_const (Real.log Real.pi)).add (hc.log hG.ne')
  refine h.congr_deriv ?_
  rw [psiR, dg]
  ring

/-! ### The completed zeta function at real arguments -/

theorem xi_ofReal_of_one_lt {x : ℝ} (hx : 1 < x) :
    xi K (x : ℂ) = ((x * (x - 1) *
      Real.exp (x * g K + (InfinitePlace.nrRealPlaces K : ℝ) * lgR x +
        (InfinitePlace.nrComplexPlaces K : ℝ) * lgC x) * zetaR K x : ℝ) : ℂ) := by
  rw [xi_eq_of_one_lt_re K (by simpa using hx), dedekindZeta_ofReal K hx,
    zetaGammaFactor_ofReal K (by linarith)]
  push_cast
  ring

theorem xi_conj (s : ℂ) : xi K ((starRingEnd ℂ) s) = (starRingEnd ℂ) (xi K s) := by
  have hf : Differentiable ℂ (conj ∘ xi K ∘ conj) := fun z => by
    simpa using (differentiable_xi K (conj z)).conj_conj
  have hfreq : ∃ᶠ z in nhdsWithin (2 : ℂ) {(2 : ℂ)}ᶜ, (conj ∘ xi K ∘ conj) z = xi K z := by
    have ht : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin (2 : ℝ) (Set.Ioi 2))
        (nhdsWithin (2 : ℂ) {(2 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.continuousAt (x := (2 : ℝ))).tendsto
        exact (by simpa using this : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhds 2) (nhds 2)).mono_left
          nhdsWithin_le_nhds
      · refine eventually_mem_nhdsWithin.mono fun x hx => ?_
        have hx' : (2 : ℝ) < x := hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have : x = 2 := by exact_mod_cast h
        linarith
    refine ht.frequently (Filter.Eventually.frequently ?_)
    refine eventually_mem_nhdsWithin.mono fun x hx => ?_
    have hx' : (2 : ℝ) < x := hx
    simp only [Function.comp_apply, Complex.conj_ofReal]
    rw [xi_ofReal_of_one_lt K (by linarith), Complex.conj_ofReal]
  have heq : conj ∘ xi K ∘ conj = xi K :=
    AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf.analyticAt z)
      (fun z _ => (differentiable_xi K).analyticAt z) hfreq
  have := congrFun heq (conj s)
  simp only [Function.comp_apply, Complex.conj_conj] at this
  exact this.symm

theorem xi_ofReal (x : ℝ) : xi K (x : ℂ) = (xiR K x : ℂ) := by
  have h := xi_conj K (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.mp h.symm).symm

theorem xiR_eq {x : ℝ} (hx : 1 < x) : xiR K x = x * (x - 1) *
    Real.exp (x * g K + (InfinitePlace.nrRealPlaces K : ℝ) * lgR x +
      (InfinitePlace.nrComplexPlaces K : ℝ) * lgC x) * zetaR K x := by
  rw [xiR, xi_ofReal_of_one_lt K hx, Complex.ofReal_re]

theorem hasDerivAt_xiR (x : ℝ) :
    HasDerivAt (xiR K) ((deriv (xi K) (x : ℂ)).re) x :=
  (differentiable_xi K (x : ℂ)).hasDerivAt.real_of_complex

theorem S_eq_re (x : ℝ) : S K x = (deriv (xi K) (x : ℂ) / xi K (x : ℂ)).re := by
  rw [S, (hasDerivAt_xiR K x).deriv, xi_ofReal K x, Complex.div_ofReal_re]

theorem xiR_pos {x : ℝ} (hx : 1 < x) : 0 < xiR K x := by
  rw [xiR_eq K hx]
  have hz : 0 < zetaR K x := lt_of_lt_of_le one_pos (one_le_zetaR K hx)
  have h1 : 0 < x := by linarith
  have h2 : 0 < x - 1 := by linarith
  positivity

theorem log_xiR_eq {x : ℝ} (hx : 1 < x) :
    Real.log (xiR K x) = Real.log x + Real.log (x - 1) + x * g K +
      (InfinitePlace.nrRealPlaces K : ℝ) * lgR x + (InfinitePlace.nrComplexPlaces K : ℝ) * lgC x +
      Real.log (zetaR K x) := by
  have hz : 0 < zetaR K x := lt_of_lt_of_le one_pos (one_le_zetaR K hx)
  have h1 : 0 < x := by linarith
  have h2 : 0 < x - 1 := by linarith
  rw [xiR_eq K hx, Real.log_mul (by positivity) hz.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul h1.ne' h2.ne', Real.log_exp]
  ring

theorem S_eq {x : ℝ} (hx : 1 < x) : S K x = 1 / x + 1 / (x - 1) + g K +
    (InfinitePlace.nrRealPlaces K : ℝ) * psiR x + (InfinitePlace.nrComplexPlaces K : ℝ) * psiC x -
    Z K x := by
  have hz : 0 < zetaR K x := lt_of_lt_of_le one_pos (one_le_zetaR K hx)
  have h1 : 0 < x := by linarith
  have h2 : 0 < x - 1 := by linarith
  have hL : HasDerivAt (fun y : ℝ => Real.log y + Real.log (y - 1) + y * g K +
      (InfinitePlace.nrRealPlaces K : ℝ) * lgR y + (InfinitePlace.nrComplexPlaces K : ℝ) * lgC y +
      Real.log (zetaR K y))
      (1 / x + 1 / (x - 1) + g K + (InfinitePlace.nrRealPlaces K : ℝ) * psiR x +
        (InfinitePlace.nrComplexPlaces K : ℝ) * psiC x + deriv (zetaR K) x / zetaR K x) x := by
    have ha : HasDerivAt (fun y : ℝ => Real.log y) (1 / x) x := by
      simpa using (hasDerivAt_id x).log h1.ne'
    have hb : HasDerivAt (fun y : ℝ => Real.log (y - 1)) (1 / (x - 1)) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).log h2.ne'
    have hc : HasDerivAt (fun y : ℝ => y * g K) (g K) x := by
      simpa using (hasDerivAt_id x).mul_const (g K)
    have hd := (hasDerivAt_lgR h1).const_mul (InfinitePlace.nrRealPlaces K : ℝ)
    have he := (hasDerivAt_lgC h1).const_mul (InfinitePlace.nrComplexPlaces K : ℝ)
    have hf := (zetaR_differentiableAt K hx).hasDerivAt.log hz.ne'
    exact ((((ha.add hb).add hc).add hd).add he).add hf
  have hev : (fun y : ℝ => Real.log (xiR K y)) =ᶠ[nhds x] (fun y : ℝ => Real.log y +
      Real.log (y - 1) + y * g K + (InfinitePlace.nrRealPlaces K : ℝ) * lgR y +
      (InfinitePlace.nrComplexPlaces K : ℝ) * lgC y + Real.log (zetaR K y)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact log_xiR_eq K hy
  have h3 : HasDerivAt (fun y : ℝ => Real.log (xiR K y)) (deriv (xiR K) x / xiR K x) x :=
    (hasDerivAt_xiR K x).differentiableAt.hasDerivAt.log (xiR_pos K hx).ne'
  have h4 := h3.unique (hL.congr_of_eventuallyEq hev)
  rw [S, h4, Z]
  ring

end CMClassNumber
