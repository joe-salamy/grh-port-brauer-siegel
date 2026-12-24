module

public import ClaimProof.CMClassNumber.ERH

/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
public import ClaimProof.BrauerSiegel.Core
public import ClaimProof.BrauerSiegel.PrimeLimit
public import ClaimProof.BrauerSiegel.SigmaLimit
public import ClaimProof.BrauerSiegel.Torsion
public import ClaimProof.BrauerSiegel.Local
public import ClaimProof.BrauerSiegel.Hermite
public import ClaimProof.CMClassNumber.Bridge
public import ClaimProof.Odlyzko.Corollaries.BasicInequality

@[expose] public section

/-!
# The generalized Brauer–Siegel theorem and the Basic Inequality under GRH
(Tsfasman–Vlăduţ, arXiv:math/0205129, GRH Theorem A / 3.1 and GRH Theorem D / 7.2): with GRH as
a hypothesis, and for families of totally real or CM number fields.

Main statements:
* `basicInequality_of_zetaGRH`, `basicInequality_totallyReal_or_cm`: the GRH Basic Inequality;
* `brauerSiegel_of_zetaGRH`: for an asymptotically exact family with GRH for each `ζ_{K_j}`,
  `log(h_j R_j)/g_j → 1 + ∑_q φ_q log(q/(q-1)) - φ_ℝ log 2 - φ_ℂ log 2π` and
  `log(κ_j)/g_j → ∑_q φ_q log(q/(q-1))`;
* `brauerSiegel_totallyReal`, `brauerSiegel_cm`, `brauerSiegel_totallyReal_or_cm`: the same with
  GRH supplied by the two axioms of `Upstream.lean` (theorems of AxiomMath/erh-totally-real,
  assumed here, not proved);
* `brauerSiegel_classical_*`: the classical Brauer–Siegel limit `log(hR)/g → 1` when
  `[K_j:ℚ]/g_j → 0`, with no normality assumption.
-/

noncomputable section
open NumberField Filter Topology

namespace BrauerSiegel

/-- GRH for `ζ_K`, `K` totally real: the axiom `LiteratureERH.totallyReal_poleRemovedZeta` of
`Upstream.lean` (a theorem of AxiomMath/erh-totally-real, assumed here). -/
theorem zetaGRH_of_isTotallyReal (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ZetaGRH K :=
  fun _ hρ => LiteratureERH.totallyReal_poleRemovedZeta K hρ

/-- GRH for `ζ_K`, `K` a CM field: the axiom `LiteratureERH.cm_poleRemovedZeta` of
`Upstream.lean` (a theorem of AxiomMath/erh-totally-real, assumed here). -/
theorem zetaGRH_of_isCMField (K : Type) [Field K] [NumberField K] [IsCMField K] : ZetaGRH K :=
  fun _ hρ => LiteratureERH.cm_poleRemovedZeta K hρ

theorem zetaGRH_of_isTotallyReal_or_isCMField (K : Type) [Field K] [NumberField K]
    (hK : IsTotallyReal K ∨ IsCMField K) : ZetaGRH K := by
  rcases hK with h | h
  · exact zetaGRH_of_isTotallyReal K
  · exact zetaGRH_of_isCMField K

section family
variable (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]

/-! ### The Basic Inequality (GRH Theorem A / Corollary A / 3.1) -/

/-- **GRH Basic Inequality** (Tsfasman–Vlăduţ, GRH Theorem 3.1): for an asymptotically exact
family of number fields satisfying GRH,
`∑_q φ_q log q/(√q - 1) + φ_ℝ (log 2√(2π) + π/4 + γ/2) + φ_ℂ (log 8π + γ) ≤ 1`.
(Proved in the vendored library `Odlyzko`, file `Odlyzko/Corollaries/BasicInequality.lean`;
restated here for `IsAsymptoticallyExact`.) -/
theorem basicInequality_of_zetaGRH {φR φC : ℝ} {φ : ℕ → ℝ}
    (h : IsAsymptoticallyExact K φR φC φ) :
    Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1)) ∧
    ∑' q : ℕ, φ q * Real.log q / (Real.sqrt q - 1) + φR * aR + φC * aC ≤ 1 := by
  have hgen : ∀ j, Real.log ((|discr (K j)| : ℤ) : ℝ) / 2 = genus (K j) := fun j => by
    rw [genus_eq, Int.cast_abs]
  have hd : Tendsto (fun j => Real.log ((|discr (K j)| : ℤ) : ℝ)) atTop atTop := by
    refine (h.genus_tendsto.const_mul_atTop (zero_lt_two' ℝ)).congr fun j => ?_
    rw [← hgen j]
    ring
  exact Odlyzko.basic_inequality_family K (fun j => CMClassNumber.zetaGRH_all (K j)) hd φR φC φ
    (by simpa only [hgen] using h.real) (by simpa only [hgen] using h.complex)
    (fun q => by
      simp only [hgen]
      exact h.prime q)

/-! ### The generalized Brauer–Siegel theorem (GRH Theorem D / Corollary D / 7.2) -/

/-- GRH Theorem 7.2 with the local factors written as `lf q 1 = -log(1 - q⁻¹)`. -/
theorem brauerSiegel_lf (hGRH : ∀ j, ZetaGRH (K j)) {φR φC : ℝ} {φ : ℕ → ℝ}
    (h : IsAsymptoticallyExact K φR φC φ) :
    Summable (fun q : ℕ => φ q * lf q 1) ∧
    Tendsto (fun j => Real.log (classNumber (K j) * Units.regulator (K j)) / genus (K j)) atTop
      (𝓝 (1 + ∑' q : ℕ, φ q * lf q 1 - φR * Real.log 2 - φC * Real.log (2 * Real.pi))) ∧
    Tendsto (fun j => Real.log (dedekindZeta_residue (K j)) / genus (K j)) atTop
      (𝓝 (∑' q : ℕ, φ q * lf q 1)) := by
  have hφ0 : ∀ q, 0 ≤ φ q := (localConstraints h).phi_nonneg
  have hs1 : Summable (fun q : ℕ => φ q * lf q 1) :=
    summable_phi_lf_one hφ0 (basicInequality_of_zetaGRH K h).1
  have hx := tendsto_log_xiOne_div_genus hGRH h (fun σ => ∑' q : ℕ, φ q * lf q σ)
    (fun σ hσ => (tendsto_log_zetaR_div_genus h hσ).2) (tendsto_tsum_lf hφ0 hs1)
    tendsto_lgR tendsto_lgC tendsto_lam tendsto_lam_mul_psiR tendsto_lam_mul_psiC
  have hpos : ∀ᶠ j in atTop, 0 < genus (K j) := h.genus_tendsto.eventually_gt_atTop 0
  refine ⟨hs1, ?_, ?_⟩
  · have hw := tendsto_log_torsionOrder_div_genus h
    have key := (hx.add hw).sub ((h.real.add h.complex).mul_const (Real.log 2))
    have hlim : 1 - φC * Real.log Real.pi + ∑' q : ℕ, φ q * lf q 1 + 0 - (φR + φC) * Real.log 2 =
        1 + ∑' q : ℕ, φ q * lf q 1 - φR * Real.log 2 - φC * Real.log (2 * Real.pi) := by
      rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
      ring
    rw [← hlim]
    refine key.congr fun j => ?_
    rw [log_classNumber_mul_regulator]
    ring
  · have key := (hx.add (h.complex.mul_const (Real.log Real.pi))).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    have hlim : 1 - φC * Real.log Real.pi + ∑' q : ℕ, φ q * lf q 1 + φC * Real.log Real.pi - 1 =
        ∑' q : ℕ, φ q * lf q 1 := by ring
    rw [← hlim]
    refine key.congr' ?_
    filter_upwards [hpos] with j hj
    rw [log_residue]
    field_simp

/-- **Generalized Brauer–Siegel theorem under GRH** (Tsfasman–Vlăduţ, GRH Theorem D / 7.2):
for an asymptotically exact family `K_j` of number fields each satisfying GRH for `ζ_{K_j}`,
the series `∑_q φ_q log(q/(q-1))` converges and
`lim log(h_j R_j)/g_j = 1 + ∑_q φ_q log(q/(q-1)) - φ_ℝ log 2 - φ_ℂ log 2π`,
`lim log(κ_j)/g_j = ∑_q φ_q log(q/(q-1))`,
where `h`, `R`, `κ`, `g` are the class number, the regulator, the residue of `ζ_K` at `1` and
the genus `log √|d_K|`. No normality assumption. -/
theorem brauerSiegel_of_zetaGRH {φR φC : ℝ} {φ : ℕ → ℝ}
    (h : IsAsymptoticallyExact K φR φC φ) :
    Summable (fun q : ℕ => φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1))) ∧
    Tendsto (fun j => Real.log (classNumber (K j) * Units.regulator (K j)) / genus (K j)) atTop
      (𝓝 (1 + ∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1))
        - φR * Real.log 2 - φC * Real.log (2 * Real.pi))) ∧
    Tendsto (fun j => Real.log (dedekindZeta_residue (K j)) / genus (K j)) atTop
      (𝓝 (∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1)))) := by
  have hfun : (fun q : ℕ => φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1))) = fun q => φ q * lf q 1 := by
    funext q
    rw [lf_one]
  rw [hfun]
  exact brauerSiegel_lf K (fun j => CMClassNumber.zetaGRH_all (K j)) h

/-- The generalized Brauer–Siegel theorem and the Basic Inequality for a family in which every
field is totally real or CM: GRH is supplied by the two axioms of `Upstream.lean`, so the
statement is conditional on these two axioms and on nothing else. -/
theorem brauerSiegel_totallyReal_or_cm (hK : ∀ j, IsTotallyReal (K j) ∨ IsCMField (K j))
    {φR φC : ℝ} {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K φR φC φ) :
    Summable (fun q : ℕ => φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1))) ∧
    Tendsto (fun j => Real.log (classNumber (K j) * Units.regulator (K j)) / genus (K j)) atTop
      (𝓝 (1 + ∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1))
        - φR * Real.log 2 - φC * Real.log (2 * Real.pi))) ∧
    Tendsto (fun j => Real.log (dedekindZeta_residue (K j)) / genus (K j)) atTop
      (𝓝 (∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1)))) :=
  brauerSiegel_of_zetaGRH K h

/-- **Basic Inequality for families of totally real or CM fields** (GRH Theorem A, with GRH
supplied by the two axioms of `Upstream.lean`). -/
theorem basicInequality_totallyReal_or_cm (hK : ∀ j, IsTotallyReal (K j) ∨ IsCMField (K j))
    {φR φC : ℝ} {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K φR φC φ) :
    Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1)) ∧
    ∑' q : ℕ, φ q * Real.log q / (Real.sqrt q - 1) + φR * aR + φC * aC ≤ 1 :=
  basicInequality_of_zetaGRH K h

/-- In a family of totally real fields `φ_ℂ = 0`. -/
theorem phiC_eq_zero_of_isTotallyReal [∀ j, IsTotallyReal (K j)] {φR φC : ℝ} {φ : ℕ → ℝ}
    (h : IsAsymptoticallyExact K φR φC φ) : φC = 0 := by
  refine tendsto_nhds_unique h.complex ?_
  have : (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) / genus (K j)) = fun _ => 0 := by
    funext j
    rw [IsTotallyReal.nrComplexPlaces_eq_zero, Nat.cast_zero, zero_div]
  rw [this]
  exact tendsto_const_nhds

/-- In a family of CM (or just totally complex) fields `φ_ℝ = 0`. -/
theorem phiR_eq_zero_of_isTotallyComplex [∀ j, IsTotallyComplex (K j)] {φR φC : ℝ} {φ : ℕ → ℝ}
    (h : IsAsymptoticallyExact K φR φC φ) : φR = 0 := by
  refine tendsto_nhds_unique h.real ?_
  have : (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) / genus (K j)) = fun _ => 0 := by
    funext j
    rw [IsTotallyComplex.nrRealPlaces_eq_zero, Nat.cast_zero, zero_div]
  rw [this]
  exact tendsto_const_nhds

/-- **Generalized Brauer–Siegel for totally real families** (no GRH hypothesis: GRH is the axiom
`LiteratureERH.totallyReal_poleRemovedZeta`). Here `φ_ℂ = 0`. -/
theorem brauerSiegel_totallyReal [∀ j, IsTotallyReal (K j)] {φR : ℝ} {φ : ℕ → ℝ}
    (h : IsAsymptoticallyExact K φR 0 φ) :
    Summable (fun q : ℕ => φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1))) ∧
    Tendsto (fun j => Real.log (classNumber (K j) * Units.regulator (K j)) / genus (K j)) atTop
      (𝓝 (1 + ∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - φR * Real.log 2)) ∧
    Tendsto (fun j => Real.log (dedekindZeta_residue (K j)) / genus (K j)) atTop
      (𝓝 (∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1)))) := by
  have := brauerSiegel_of_zetaGRH K h
  simpa only [zero_mul, sub_zero] using this

/-- **Generalized Brauer–Siegel for CM families** (no GRH hypothesis: GRH is the axiom
`LiteratureERH.cm_poleRemovedZeta`). Here `φ_ℝ = 0`. -/
theorem brauerSiegel_cm [∀ j, IsCMField (K j)] {φC : ℝ} {φ : ℕ → ℝ}
    (h : IsAsymptoticallyExact K 0 φC φ) :
    Summable (fun q : ℕ => φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1))) ∧
    Tendsto (fun j => Real.log (classNumber (K j) * Units.regulator (K j)) / genus (K j)) atTop
      (𝓝 (1 + ∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - φC * Real.log (2 * Real.pi))) ∧
    Tendsto (fun j => Real.log (dedekindZeta_residue (K j)) / genus (K j)) atTop
      (𝓝 (∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1)))) := by
  have := brauerSiegel_of_zetaGRH K h
  simpa only [zero_mul, sub_zero] using this

/-! ### The classical Brauer–Siegel theorem without normality (asymptotically bad families) -/

/-- **Brauer–Siegel under GRH, without normality**: if `g_j → ∞` and `[K_j:ℚ]/g_j → 0`
(i.e. the root discriminants tend to infinity), then `log(h_j R_j)/g_j → 1` and
`log(κ_j)/g_j → 0`. -/
theorem brauerSiegel_classical_of_zetaGRH (hGRH : ∀ j, ZetaGRH (K j))
    (hg : Tendsto (fun j => genus (K j)) atTop atTop)
    (hn : Tendsto (fun j => (Module.finrank ℚ (K j) : ℝ) / genus (K j)) atTop (𝓝 0)) :
    Tendsto (fun j => Real.log (classNumber (K j) * Units.regulator (K j)) / genus (K j)) atTop
      (𝓝 1) ∧
    Tendsto (fun j => Real.log (dedekindZeta_residue (K j)) / genus (K j)) atTop (𝓝 0) := by
  have := (brauerSiegel_of_zetaGRH K (isAsymptoticallyExact_of_degree_small hg hn)).2
  simpa only [zero_mul, tsum_zero, add_zero, sub_zero] using this

/-- The classical Brauer–Siegel limit for families of totally real or CM fields with
`[K_j:ℚ]/g_j → 0`: no normality and no GRH hypothesis (GRH is the two axioms of `Upstream.lean`). -/
theorem brauerSiegel_classical_totallyReal_or_cm
    (hK : ∀ j, IsTotallyReal (K j) ∨ IsCMField (K j))
    (hg : Tendsto (fun j => genus (K j)) atTop atTop)
    (hn : Tendsto (fun j => (Module.finrank ℚ (K j) : ℝ) / genus (K j)) atTop (𝓝 0)) :
    Tendsto (fun j => Real.log (classNumber (K j) * Units.regulator (K j)) / genus (K j)) atTop
      (𝓝 1) ∧
    Tendsto (fun j => Real.log (dedekindZeta_residue (K j)) / genus (K j)) atTop (𝓝 0) :=
  brauerSiegel_classical_of_zetaGRH K
    (fun j => zetaGRH_of_isTotallyReal_or_isCMField (K j) (hK j)) hg hn

/-- **Bounded degree** (e.g. real quadratic fields, where this is Siegel's theorem
`log(h R) ~ log √d`): for pairwise non-isomorphic totally real or CM fields of degree `≤ N`,
`log(h_j R_j)/g_j → 1`. -/
theorem brauerSiegel_bounded_degree_totallyReal_or_cm
    (hK : ∀ j, IsTotallyReal (K j) ∨ IsCMField (K j))
    (hiso : Pairwise fun i j => IsEmpty (K i ≃+* K j)) (N : ℕ)
    (hN : ∀ j, Module.finrank ℚ (K j) ≤ N) :
    Tendsto (fun j => Real.log (classNumber (K j) * Units.regulator (K j)) / genus (K j)) atTop
      (𝓝 1) := by
  have hg := tendsto_genus_atTop_of_pairwise_not_iso hiso
  refine (brauerSiegel_classical_totallyReal_or_cm K hK hg ?_).1
  have hinv : Tendsto (fun j => (N : ℝ) * (genus (K j))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hg).const_mul (N : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [hg.eventually_gt_atTop 0] with j hj
    exact div_nonneg (Nat.cast_nonneg _) hj.le
  · filter_upwards [hg.eventually_gt_atTop 0] with j hj
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hN j)) hj.le

end family

end BrauerSiegel
