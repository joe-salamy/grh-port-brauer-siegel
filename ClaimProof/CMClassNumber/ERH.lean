module

public import ClaimProof.CMClassNumber.Defs
public import Mathlib
public import ClaimProof.CMClassNumber.BridgeUncond
public import ClaimProof.Odlyzko.NumberField.ZetaLogDeriv
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

@[expose] public section

/-!
# Unconditional nonvanishing of the completed Dedekind zeta function

The upstream axioms are replaced by the OAI proof of the extended Riemann hypothesis
(`OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`) together with
the classical zero-free half-plane `Re s > 1` from the Euler product and the elementary
`3 + 4 cos θ + cos 2θ ≥ 0` argument for the line `Re s = 1`.
-/

noncomputable section

open NumberField Filter Topology

namespace CMClassNumber

variable (K : Type) [Field K] [NumberField K]

private lemma differentiable_zetaStar' : Differentiable ℂ (zetaStar K) := by
  rw [zetaStar_eq_zetaStarModel K]
  exact differentiable_zetaStarModel K

private lemma zetaStar_one_ne_zero' : zetaStar K 1 ≠ 0 := by
  rw [zetaStar_one]
  exact_mod_cast dedekindZeta_residue_ne_zero K

lemma zetaStar_analyticOrderAt_ne_top (s : ℂ) :
    analyticOrderAt (zetaStar K) s ≠ ⊤ := by
  intro h
  have hzero : zetaStar K = 0 :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
      (fun z => (differentiable_zetaStar' K).analyticAt z)).mp h
  have h1 := zetaStar_one K
  rw [hzero] at h1
  have hres : (dedekindZeta_residue K : ℂ) ≠ 0 := by
    exact_mod_cast dedekindZeta_residue_ne_zero K
  exact hres h1.symm

lemma zetaStar_one_ne_zero : zetaStar K 1 ≠ 0 := by
  rw [zetaStar_one]
  exact_mod_cast dedekindZeta_residue_ne_zero K

lemma analyticOrderNatAt_zetaStar_one :
    analyticOrderNatAt (zetaStar K) 1 = 0 := by
  have hana : AnalyticAt ℂ (zetaStar K) 1 := (differentiable_zetaStar' K).analyticAt 1
  have hord : analyticOrderAt (zetaStar K) 1 = 0 :=
    hana.analyticOrderAt_eq_zero.mpr (zetaStar_one_ne_zero' K)
  have hfin := zetaStar_analyticOrderAt_ne_top K 1
  have hcast := Nat.cast_analyticOrderNatAt (f := zetaStar K) (z₀ := (1 : ℂ)) hfin
  rw [hord] at hcast
  exact_mod_cast hcast

lemma zetaStar_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : zetaStar K s ≠ 0 := by
  rw [zetaStar_eq_of_one_lt_re' K hs]
  refine mul_ne_zero ?_ (Odlyzko.dedekindZeta_ne_zero_of_one_lt_re K hs)
  rw [sub_ne_zero]
  intro h
  rw [h] at hs
  norm_num at hs

lemma logDeriv_zetaStar_eq {s : ℂ} (hs : 1 < s.re) :
    logDeriv (zetaStar K) s = 1 / (s - 1) + logDeriv (dedekindZeta K) s := by
  have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have heq : zetaStar K =ᶠ[𝓝 s] fun z => (z - 1) * dedekindZeta K z := by
    filter_upwards [hopen] with z hz
    exact zetaStar_eq_of_one_lt_re' K hz
  have hlogeq := logDeriv_congr_nhds heq
  have hval : logDeriv (zetaStar K) s =
      logDeriv (fun z : ℂ => (z - 1) * dedekindZeta K z) s := by
    have h : ∀ᶠ z in 𝓝 s,
        logDeriv (zetaStar K) z = logDeriv (fun z : ℂ => (z - 1) * dedekindZeta K z) z := hlogeq
    exact h.self_of_nhds
  rw [hval]
  change logDeriv ((fun z : ℂ => z - 1) * dedekindZeta K) s = _
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := by linear_combination h
    rw [this] at hs
    norm_num at hs
  have hζne : dedekindZeta K s ≠ 0 := Odlyzko.dedekindZeta_ne_zero_of_one_lt_re K hs
  have hζd : DifferentiableAt ℂ (dedekindZeta K) s :=
    Odlyzko.dedekindZeta_differentiableAt_of_one_lt_re K hs
  have hid : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
  rw [logDeriv_mul s hs1 hζne hid hζd]
  have hone : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    simp [logDeriv_apply]
  rw [hone]

lemma neg_logDeriv_eq_inv_sub {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (dedekindZeta K) s) =
      1 / (s - 1) - logDeriv (zetaStar K) s := by
  rw [logDeriv_zetaStar_eq K hs]
  ring

/-- Local asymptotic of the logarithmic derivative at a zero of finite analytic order. -/
lemma tendsto_sub_mul_logDeriv {f : ℂ → ℂ} {s₀ : ℂ}
    (hf : Differentiable ℂ f) (hnot : analyticOrderAt f s₀ ≠ ⊤) :
    Tendsto (fun z : ℂ => (z - s₀) * logDeriv f z) (𝓝[≠] s₀)
      (𝓝 (analyticOrderNatAt f s₀ : ℂ)) := by
  have hana : AnalyticAt ℂ f s₀ := hf.analyticAt s₀
  obtain ⟨g, hg_ana, hg0, hfg⟩ := (hana.analyticOrderAt_ne_top).mp hnot
  set n := analyticOrderNatAt f s₀
  have hgdiff : DifferentiableAt ℂ g s₀ := hg_ana.differentiableAt
  have hgcont : ContinuousAt g s₀ := hgdiff.continuousAt
  have hlogg_cont : ContinuousAt (logDeriv g) s₀ := by
    have hderiv : ContinuousAt (deriv g) s₀ := (hg_ana.deriv.differentiableAt).continuousAt
    simpa [logDeriv] using hderiv.div hgcont hg0
  have hfg' : f =ᶠ[𝓝[≠] s₀] fun z => (z - s₀) ^ n * g z := by
    filter_upwards [hfg.filter_mono nhdsWithin_le_nhds] with z hz
    simpa [smul_eq_mul] using hz
  have hgdiff_ev : ∀ᶠ z in 𝓝[≠] s₀, DifferentiableAt ℂ g z := by
    have h := hg_ana.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds (a := s₀) (s := {s₀}ᶜ))
    filter_upwards [h] with z hz
    exact hz.differentiableAt
  have hgne_ev : ∀ᶠ z in 𝓝[≠] s₀, g z ≠ 0 := by
    have h := (hgcont.eventually_ne hg0).filter_mono (nhdsWithin_le_nhds (a := s₀) (s := {s₀}ᶜ))
    exact h
  have hlog_f : ∀ᶠ z in 𝓝[≠] s₀,
      logDeriv f z = (n : ℂ) / (z - s₀) + logDeriv g z := by
    have hcongr := (logDeriv_congr_nhdsNE hfg')
    filter_upwards [hcongr, hgdiff_ev, hgne_ev, self_mem_nhdsWithin] with z hz hgd hgn hzne
    rw [hz]
    change logDeriv ((fun w : ℂ => (w - s₀) ^ n) * g) z = _
    have hpow : (fun w : ℂ => (w - s₀) ^ n) z ≠ 0 := by
      simp only
      exact pow_ne_zero n (sub_ne_zero.mpr hzne)
    have hpowd : DifferentiableAt ℂ (fun w : ℂ => (w - s₀) ^ n) z :=
      ((differentiableAt_id.sub_const s₀).pow n)
    rw [logDeriv_mul z hpow hgn hpowd hgd]
    have h1 : logDeriv (fun w : ℂ => (w - s₀) ^ n) z = (n : ℂ) / (z - s₀) := by
      have hpowfun : logDeriv (fun w : ℂ => (w - s₀) ^ n) z =
          (n : ℂ) * logDeriv (fun w : ℂ => w - s₀) z :=
        logDeriv_fun_pow (f := fun w : ℂ => w - s₀) (x := z)
          (differentiableAt_id.sub_const s₀) n
      rw [hpowfun]
      have hsub : logDeriv (fun w : ℂ => w - s₀) z = 1 / (z - s₀) := by
        simp [logDeriv_apply]
      rw [hsub]
      ring
    rw [h1]
  have hsub : Tendsto (fun z : ℂ => z - s₀) (𝓝[≠] s₀) (𝓝 0) := by
    have hcont : Continuous (fun z : ℂ => z - s₀) :=
      continuous_id.sub (continuous_const (y := s₀))
    have h := hcont.continuousAt (x := s₀)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun z : ℂ => (z - s₀) * logDeriv g z) (𝓝[≠] s₀) (𝓝 0) := by
    have h := hsub.mul (hlogg_cont.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using h
  have hlim : Tendsto (fun z : ℂ => (n : ℂ) + (z - s₀) * logDeriv g z) (𝓝[≠] s₀)
      (𝓝 (n : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (n : ℂ))).add hprod
  refine hlim.congr' ?_
  filter_upwards [hlog_f, self_mem_nhdsWithin] with z hz hzne
  rw [hz]
  have hz0 : z - s₀ ≠ 0 := sub_ne_zero.mpr hzne
  field_simp

/-- The summand of the logarithmic derivative series at complex `s`. -/
private noncomputable def term (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ) (s : ℂ) : ℂ :=
  ((Real.log (Ideal.absNorm p.1.asIdeal) : ℝ) : ℂ) *
    Complex.exp (-(s * ((p.2 + 1 : ℕ) : ℂ)) *
      Complex.log (Ideal.absNorm p.1.asIdeal : ℂ))

private lemma hasSum_term {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ => term K p s)
      (-(logDeriv (dedekindZeta K) s)) :=
  Odlyzko.hasSum_neg_logDeriv_dedekindZeta_complex K hs

private lemma one_lt_absNorm' (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm P.asIdeal := by
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  constructor
  · simpa [Ideal.absNorm_eq_zero_iff] using P.ne_bot
  · simpa [Ideal.absNorm_eq_one_iff] using P.isPrime.ne_top

private lemma one_lt_absNorm_real' (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
  exact_mod_cast one_lt_absNorm' K P

private lemma log_norm_absNorm' (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Complex.log (Ideal.absNorm p.asIdeal : ℂ) =
      ((Real.log (Ideal.absNorm p.asIdeal) : ℝ) : ℂ) := by
  rw [← Complex.natCast_log]

private lemma term_re (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ) (σ t : ℝ) :
    (term K p ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      Real.log (Ideal.absNorm p.1.asIdeal) *
        Real.exp (-(σ * ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal)))) *
        Real.cos (t * ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal))) := by
  unfold term
  rw [log_norm_absNorm' K p.1]
  have hre : (-(((σ : ℂ) + (t : ℂ) * Complex.I) * ((p.2 + 1 : ℕ) : ℂ)) *
      ((Real.log (Ideal.absNorm p.1.asIdeal) : ℝ) : ℂ)).re =
      -(σ * ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal))) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
    ring
  have him : (-(((σ : ℂ) + (t : ℂ) * Complex.I) * ((p.2 + 1 : ℕ) : ℂ)) *
      ((Real.log (Ideal.absNorm p.1.asIdeal) : ℝ) : ℂ)).im =
      -(t * ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal))) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
    ring
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, hre, him]
  simp only [zero_mul, sub_zero, Real.cos_neg]
  ring

private noncomputable def F (σ t : ℝ) : ℝ :=
  -(logDeriv (dedekindZeta K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re

private lemma hasSum_F {σ t : ℝ} (hσ : 1 < σ) :
    HasSum (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ =>
      (term K p ((σ : ℂ) + (t : ℂ) * Complex.I)).re) (F K σ t) := by
  have hs : 1 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using hσ
  have h := Complex.hasSum_re (hasSum_term K hs)
  simpa only [F, Complex.neg_re] using h

private lemma combo_nonneg (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ)
    (σ t : ℝ) :
    0 ≤ 3 * (term K p ((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re
      + 4 * (term K p ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      + (term K p ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
  rw [term_re, term_re, term_re]
  simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_add, Real.cos_zero, mul_one]
  set L := Real.log (Ideal.absNorm p.1.asIdeal)
  set A := Real.exp (-(σ * ((p.2 + 1 : ℕ) * L)))
  set θ := t * ((p.2 + 1 : ℕ) * L)
  have hL : 0 ≤ L := Real.log_nonneg (one_lt_absNorm_real' K p.1).le
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hcosarg : Real.cos ((2 * t) * ((p.2 + 1 : ℕ) * L)) = Real.cos (2 * θ) := by
    congr 1
    simp only [θ]
    ring
  rw [hcosarg]
  have hcos : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
    rw [Real.cos_two_mul]
    nlinarith [sq_nonneg (1 + Real.cos θ)]
  have hrewrite : 3 * (L * A) + 4 * (L * A * Real.cos θ)
      + (L * A * Real.cos (2 * θ)) = L * A * (3 + 4 * Real.cos θ + Real.cos (2 * θ)) := by
    ring
  rw [hrewrite]
  exact mul_nonneg (mul_nonneg hL hA) hcos

private lemma combo_sum_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * F K σ 0 + 4 * F K σ t + F K σ (2 * t) := by
  have h0 := hasSum_F K (t := 0) hσ
  have h1 := hasSum_F K (t := t) hσ
  have h2 := hasSum_F K (t := 2 * t) hσ
  have hcomb : HasSum (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ =>
      3 * (term K p ((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re
        + 4 * (term K p ((σ : ℂ) + (t : ℂ) * Complex.I)).re
        + (term K p ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re)
      (3 * F K σ 0 + 4 * F K σ t + F K σ (2 * t)) := by
    have h0' : HasSum (fun p => 3 * (term K p ((σ : ℂ) + ((0:ℝ):ℂ) * Complex.I)).re)
        (3 * F K σ 0) := h0.mul_left 3
    have h1' : HasSum (fun p => 4 * (term K p ((σ : ℂ) + (t:ℂ) * Complex.I)).re)
        (4 * F K σ t) := h1.mul_left 4
    exact (h0'.add h1').add h2
  exact HasSum.nonneg (fun p => combo_nonneg K p σ t) hcomb


private lemma tendsto_zetaStar_logDeriv (t : ℝ) :
    Tendsto (fun σ : ℝ => (σ - 1) *
      (-(logDeriv (zetaStar K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re))
      (𝓝[>] 1)
      (𝓝 (-(analyticOrderNatAt (zetaStar K) ((1 : ℂ) + (t : ℂ) * Complex.I) : ℝ))) := by
  let s₀ : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
  let n := analyticOrderNatAt (zetaStar K) s₀
  have hgen := tendsto_sub_mul_logDeriv (f := zetaStar K) (differentiable_zetaStar' K)
    (zetaStar_analyticOrderAt_ne_top K s₀)
  have hmap : Tendsto (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
      (𝓝[>] 1) (𝓝[≠] s₀) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have h := hcont.continuousAt (x := (1 : ℝ))
      have h' : Tendsto (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) (𝓝[>] 1) (𝓝 s₀) :=
        h.tendsto.mono_left nhdsWithin_le_nhds
      simpa [s₀] using h'
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_Ioi] at hσ
      intro heq
      have hre := congrArg Complex.re heq
      simp [s₀] at hre
      linarith
  have hcomp := hgen.comp hmap
  have hreal : Tendsto (fun σ : ℝ =>
      ((((σ : ℂ) + (t : ℂ) * Complex.I) - s₀) *
        logDeriv (zetaStar K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re)
      (𝓝[>] 1) (𝓝 ((n : ℂ).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hcomp
  have hneg : Tendsto (fun σ : ℝ =>
      (-((((σ : ℂ) + (t : ℂ) * Complex.I) - s₀) *
        logDeriv (zetaStar K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re))
      (𝓝[>] 1) (𝓝 (-((n : ℂ).re))) := hreal.neg
  have hneg' : Tendsto (fun σ : ℝ =>
      (-((((σ : ℂ) + (t : ℂ) * Complex.I) - s₀) *
        logDeriv (zetaStar K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re))
      (𝓝[>] 1) (𝓝 (-(analyticOrderNatAt (zetaStar K) s₀ : ℝ))) := by
    convert hneg using 1
  clear hneg hreal
  refine hneg'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hsub : ((σ : ℂ) + (t : ℂ) * Complex.I) - s₀ = ((σ - 1 : ℝ) : ℂ) := by
    simp only [s₀]
    push_cast
    ring
  rw [hsub]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma tendsto_pole_term_zero (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun σ : ℝ => (σ - 1) *
      (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)).re) (𝓝[>] 1) (𝓝 0) := by
  have hcont : ContinuousAt (fun σ : ℝ =>
      (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)).re) (1 : ℝ) := by
    have hden : Continuous (fun σ : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) :=
      (Complex.continuous_ofReal.add continuous_const).sub continuous_const
    have hden_at : ((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1 ≠ 0 := by
      push_cast
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      simpa using mul_ne_zero htC Complex.I_ne_zero
    have h1 : ContinuousAt (fun σ : ℝ =>
        1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) (1 : ℝ) :=
      continuousAt_const.div hden.continuousAt hden_at
    exact Complex.continuous_re.continuousAt.comp h1
  have hval : (1 / (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)).re = 0 := by
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have heq : (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1) = (t : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq]
    have hI : (1 / ((t : ℂ) * Complex.I)).re = 0 := by
      simp [Complex.inv_re, Complex.mul_re]
    exact hI
  have hb : Tendsto (fun σ : ℝ =>
      (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)).re) (𝓝[>] 1) (𝓝 0) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Set.Ioi 1))
    simpa [hval] using h
  have ha : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝 0) := by
    have hcont' : Continuous (fun σ : ℝ => σ - 1) :=
      continuous_id.sub (continuous_const (y := (1 : ℝ)))
    have h := hcont'.continuousAt (x := (1 : ℝ))
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Set.Ioi 1))
  have hm := ha.mul hb
  simpa using hm

private lemma tendsto_mul_F (t : ℝ) :
    Tendsto (fun σ : ℝ => (σ - 1) * F K σ t) (𝓝[>] 1)
      (𝓝 ((if t = 0 then (1 : ℝ) else 0) -
        (analyticOrderNatAt (zetaStar K) ((1 : ℂ) + (t : ℂ) * Complex.I) : ℝ))) := by
  by_cases ht : t = 0
  · subst t
    have hz := tendsto_zetaStar_logDeriv K 0
    have hlim : Tendsto (fun σ : ℝ =>
        1 + (σ - 1) * (-(logDeriv (zetaStar K) ((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re))
        (𝓝[>] 1) (𝓝 (1 + -(analyticOrderNatAt (zetaStar K) 1 : ℝ))) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz
    have hfun : (fun σ : ℝ =>
        1 + (σ - 1) * (-(logDeriv (zetaStar K) ((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re))
        =ᶠ[𝓝[>] 1] fun σ : ℝ => (σ - 1) * F K σ 0 := by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_Ioi] at hσ
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
      have hre := congrArg Complex.re (neg_logDeriv_eq_inv_sub K hs)
      have hc : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
      have hinv : (((1 : ℂ) / ((σ : ℂ) - 1)).re) = 1 / (σ - 1) := by
        rw [hc]
        have hx : σ - 1 ≠ 0 := by linarith
        have hns : Complex.normSq ((σ - 1 : ℝ) : ℂ) = (σ - 1) ^ 2 := by
          simp [Complex.normSq]
          ring
        rw [Complex.div_re, hns]
        simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, zero_add]
        field_simp [hx]
        simp
      have hre' : -(logDeriv (dedekindZeta K) (σ : ℂ)).re =
          1 / (σ - 1) - (logDeriv (zetaStar K) (σ : ℂ)).re := by
        have h := congrArg Complex.re (neg_logDeriv_eq_inv_sub K hs)
        rw [Complex.neg_re, Complex.sub_re, hinv] at h
        exact h
      have hF : F K σ 0 = -(logDeriv (dedekindZeta K) (σ : ℂ)).re := by
        simp [F]
      rw [hF, hre']
      have hσne : σ - 1 ≠ 0 := by linarith
      field_simp [hσne]
      ring_nf
    have hlim' : Tendsto (fun σ : ℝ => (σ - 1) * F K σ 0) (𝓝[>] 1) (𝓝 1) := by
      have hlim1 : Tendsto (fun σ : ℝ =>
          1 + (σ - 1) * (-(logDeriv (zetaStar K) ((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re))
          (𝓝[>] 1) (𝓝 1) := by
        simpa [analyticOrderNatAt_zetaStar_one K] using hlim
      exact hlim1.congr' hfun
    simpa [analyticOrderNatAt_zetaStar_one K] using hlim'
  · have hz := tendsto_zetaStar_logDeriv K t
    have hp := tendsto_pole_term_zero t ht
    have hlim : Tendsto (fun σ : ℝ =>
        (σ - 1) * (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)).re +
        (σ - 1) * (-(logDeriv (zetaStar K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re))
        (𝓝[>] 1) (𝓝 (-(analyticOrderNatAt (zetaStar K)
          ((1 : ℂ) + (t : ℂ) * Complex.I) : ℝ))) := by
      have := hp.add hz
      simpa using this
    have hfun : (fun σ : ℝ =>
        (σ - 1) * (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)).re +
        (σ - 1) * (-(logDeriv (zetaStar K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re))
        =ᶠ[𝓝[>] 1] fun σ : ℝ => (σ - 1) * F K σ t := by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_Ioi] at hσ
      have hs : 1 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
        have hreq : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
        rw [hreq]
        exact hσ
      have hF : F K σ t =
          (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)).re -
            (logDeriv (zetaStar K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
        unfold F
        rw [← Complex.neg_re, neg_logDeriv_eq_inv_sub K hs, Complex.sub_re]
      rw [hF]
      ring
    have hlim' : Tendsto (fun σ : ℝ => (σ - 1) * F K σ t) (𝓝[>] 1)
        (𝓝 (-(analyticOrderNatAt (zetaStar K) ((1 : ℂ) + (t : ℂ) * Complex.I) : ℝ))) := by
      exact hlim.congr' hfun
    simpa [ht] using hlim'


private lemma zetaStar_ne_zero_of_re_eq_one {ρ : ℂ} (hre : ρ.re = 1) (hne : ρ ≠ 1) :
    zetaStar K ρ ≠ 0 := by
  set t : ℝ := ρ.im
  have ht : t ≠ 0 := by
    intro ht0
    apply hne
    apply Complex.ext
    · simp [hre]
    · simp [t, ht0]
  have hρ : ρ = (1 : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [t, hre]
    · simp [t]
  rw [hρ]
  intro hzero
  let s₀ : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
  let n := analyticOrderNatAt (zetaStar K) s₀
  let s₂ : ℂ := (1 : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I
  let n₂ := analyticOrderNatAt (zetaStar K) s₂
  have hne_top : analyticOrderAt (zetaStar K) s₀ ≠ ⊤ :=
    zetaStar_analyticOrderAt_ne_top K s₀
  have hn0 : n ≠ 0 := by
    have hnotzero : analyticOrderAt (zetaStar K) s₀ ≠ 0 := by
      rw [analyticOrderAt_ne_zero]
      exact ⟨(differentiable_zetaStar' K).analyticAt s₀, hzero⟩
    intro h
    have hcast := Nat.cast_analyticOrderNatAt (f := zetaStar K) (z₀ := s₀) hne_top
    change (n : ℕ∞) = analyticOrderAt (zetaStar K) s₀ at hcast
    rw [h] at hcast
    exact hnotzero hcast.symm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have h0 := tendsto_mul_F K 0
  have h1 := tendsto_mul_F K t
  have h2 := tendsto_mul_F K (2 * t)
  have h0' : Tendsto (fun σ : ℝ => (σ - 1) * F K σ 0) (𝓝[>] 1) (𝓝 1) := by
    simpa [analyticOrderNatAt_zetaStar_one K] using h0
  have h1' : Tendsto (fun σ : ℝ => (σ - 1) * F K σ t) (𝓝[>] 1) (𝓝 (-(n : ℝ))) := by
    simpa [s₀, n, ht] using h1
  have h2' : Tendsto (fun σ : ℝ => (σ - 1) * F K σ (2 * t)) (𝓝[>] 1) (𝓝 (-(n₂ : ℝ))) := by
    have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht
    simpa [s₂, n₂, h2t] using h2
  have hS : Tendsto (fun σ : ℝ =>
      3 * ((σ - 1) * F K σ 0) + 4 * ((σ - 1) * F K σ t) +
        ((σ - 1) * F K σ (2 * t))) (𝓝[>] 1)
      (𝓝 (3 * 1 + 4 * (-(n : ℝ)) + (-(n₂ : ℝ)))) := by
    exact ((h0'.const_mul (3 : ℝ)).add (h1'.const_mul (4 : ℝ))).add h2'
  have hS' : Tendsto (fun σ : ℝ =>
      (σ - 1) * (3 * F K σ 0 + 4 * F K σ t + F K σ (2 * t))) (𝓝[>] 1)
      (𝓝 (3 * 1 + 4 * (-(n : ℝ)) + (-(n₂ : ℝ)))) := by
    refine hS.congr' ?_
    filter_upwards with σ
    ring
  have hnonneg : ∀ᶠ σ : ℝ in 𝓝[>] 1, 0 ≤
      (σ - 1) * (3 * F K σ 0 + 4 * F K σ t + F K σ (2 * t)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simp only [Set.mem_Ioi] at hσ
    exact mul_nonneg (by linarith) (combo_sum_nonneg K hσ t)
  have hLnonneg : 0 ≤ 3 * 1 + 4 * (-(n : ℝ)) + (-(n₂ : ℝ)) :=
    ge_of_tendsto hS' hnonneg
  have hn2 : (0 : ℝ) ≤ (n₂ : ℝ) := Nat.cast_nonneg _
  have hLle : 3 * 1 + 4 * (-(n : ℝ)) + (-(n₂ : ℝ)) ≤ -1 := by
    linarith
  linarith

private lemma zetaStarModel_eq_criticalLine :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) ∧
      zetaStarModel K = g := by
  obtain ⟨g, hgdiff, hg1, hgeq, hhline⟩ :=
    OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine K
  refine ⟨g, hgdiff, hg1, hgeq, hhline, ?_⟩
  let cont_g : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation K g :=
    ⟨hgdiff, hg1, hgeq⟩
  have hzs : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation K (zetaStarModel K) := by
    refine ⟨differentiable_zetaStarModel K, ?_, fun s hs => zetaStarModel_eq_of_one_lt_re K hs⟩
    have h1 : zetaStarModel K 1 = zetaStar K 1 := by
      rw [zetaStar_eq_zetaStarModel K]
    rw [h1, zetaStar_one]
    exact_mod_cast dedekindZeta_residue_ne_zero K
  exact hzs.unique cont_g

theorem zetaGRH_all : ZetaGRH K := by
  intro ρ hρ
  by_cases hlt : ρ.re < 1
  · have hpos : 0 < ρ.re := by linarith
    obtain ⟨g, _, _, _, hline, hmod_eq⟩ := zetaStarModel_eq_criticalLine K
    intro hz
    have hmod : zetaStarModel K ρ = 0 := by
      rw [← zetaStar_eq_zetaStarModel K]
      exact hz
    have hg0 : g ρ = 0 := by
      rw [← hmod_eq]
      exact hmod
    have h := hline ρ hpos hlt hg0
    linarith
  · push_neg at hlt
    by_cases heq : ρ.re = 1
    · by_cases hρ1 : ρ = 1
      · subst hρ1
        exact zetaStar_one_ne_zero K
      · exact zetaStar_ne_zero_of_re_eq_one K heq hρ1
    · exact zetaStar_ne_zero_of_one_lt_re K (lt_of_le_of_ne hlt (Ne.symm heq))

end CMClassNumber

namespace LiteratureERH

theorem totallyReal_poleRemovedZeta (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  CMClassNumber.zetaGRH_all k ρ hρ

theorem cm_poleRemovedZeta (K : Type) [Field K] [NumberField K] [IsCMField K]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  CMClassNumber.zetaGRH_all K ρ hρ

end LiteratureERH

