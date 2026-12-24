module

/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
public import ClaimProof.BrauerSiegel.Defs

@[expose] public section

/-!
# The analytic core of GRH Theorem D

For one number field `K` with GRH and every real `σ > 1`, a two-sided bound for
`log ξ_K(1)` (`ξ_K(1) = 2^{r₁+r₂} h R / w`) in terms of `log ξ_K(σ)`; then the passage to the
limit along a family (`j → ∞` first, `σ → 1⁺` afterwards).
-/

noncomputable section
open NumberField Filter Topology

namespace BrauerSiegel

section finite
variable (K : Type) [Field K] [NumberField K]

/-- Upper bound: `log ξ_K(1) ≤ log ξ_K(σ)` (as `ξ'/ξ ≥ 0` on `(1/2, ∞)` under GRH). -/
theorem log_xiOne_le (hK : ZetaGRH K) {σ : ℝ} (hσ : 1 < σ) :
    Real.log (CMClassNumber.xiOne K) ≤ Real.log σ + Real.log (σ - 1) + σ * genus K +
      (InfinitePlace.nrRealPlaces K : ℝ) * CMClassNumber.lgR σ +
      (InfinitePlace.nrComplexPlaces K : ℝ) * CMClassNumber.lgC σ +
      Real.log (CMClassNumber.zetaR K σ) := by
  have hK' : CMClassNumber.ZetaGRH K := (zetaGRH_iff_cm K).mp hK
  have h1 := CMClassNumber.log_xiR_lower K hK' hσ.le
  have h2 := CMClassNumber.S_nonneg K hK' (x := σ) (by linarith)
  have h3 : 0 ≤ σ * (σ - 1) / (2 * σ - 1) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h4 := mul_nonneg h3 h2
  rw [CMClassNumber.xiR_one, CMClassNumber.log_xiR_eq K hσ] at h1
  rw [genus_eq_g]
  linarith

theorem lam_nonneg_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) : 0 ≤ lam σ :=
  mul_nonneg (by linarith) (Real.log_nonneg (by linarith))

/-- Lower bound: `log ξ_K(σ) - log ξ_K(1) ≤ lam σ · ξ'/ξ(σ)` (Harnack under GRH), and
`ξ'/ξ(σ) ≤ 1/σ + 1/(σ-1) + g + r₁ ψ_ℝ(σ) + r₂ ψ_ℂ(σ)` since `-ζ'/ζ(σ) ≥ 0`. -/
theorem le_log_xiOne (hK : ZetaGRH K) {σ : ℝ} (hσ : 1 < σ) :
    Real.log σ + Real.log (σ - 1) + σ * genus K +
      (InfinitePlace.nrRealPlaces K : ℝ) * CMClassNumber.lgR σ +
      (InfinitePlace.nrComplexPlaces K : ℝ) * CMClassNumber.lgC σ +
      Real.log (CMClassNumber.zetaR K σ) -
      lam σ * (1 / σ + 1 / (σ - 1) + genus K +
        (InfinitePlace.nrRealPlaces K : ℝ) * CMClassNumber.psiR σ +
        (InfinitePlace.nrComplexPlaces K : ℝ) * CMClassNumber.psiC σ)
      ≤ Real.log (CMClassNumber.xiOne K) := by
  have hK' : CMClassNumber.ZetaGRH K := (zetaGRH_iff_cm K).mp hK
  have h1 := CMClassNumber.log_xiR_upper K hK' hσ.le
  have h2 := CMClassNumber.S_eq K hσ
  have h3 := CMClassNumber.Z_nonneg K hσ
  have h4 : 0 ≤ lam σ := lam_nonneg_of_one_le hσ.le
  have hl : (σ - 1 / 2) * Real.log (2 * σ - 1) = lam σ := rfl
  rw [CMClassNumber.xiR_one, CMClassNumber.log_xiR_eq K hσ, hl] at h1
  rw [genus_eq_g]
  have h5 : lam σ * CMClassNumber.S K σ ≤ lam σ * (1 / σ + 1 / (σ - 1) + CMClassNumber.g K +
        (InfinitePlace.nrRealPlaces K : ℝ) * CMClassNumber.psiR σ +
        (InfinitePlace.nrComplexPlaces K : ℝ) * CMClassNumber.psiC σ) :=
    mul_le_mul_of_nonneg_left (by rw [h2]; linarith) h4
  linarith

/-- The class number formula at `s = 1`, in logarithmic form:
`log(h R) = log ξ_K(1) + log w - (r₁ + r₂) log 2`. -/
theorem log_classNumber_mul_regulator :
    Real.log ((classNumber K : ℝ) * Units.regulator K) =
      Real.log (CMClassNumber.xiOne K) + Real.log (Units.torsionOrder K : ℝ) -
        ((InfinitePlace.nrRealPlaces K : ℝ) + (InfinitePlace.nrComplexPlaces K : ℝ)) * Real.log 2 := by
  have hR := Units.regulator_pos K
  have hw : (0 : ℝ) < Units.torsionOrder K := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  have hh : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
  have h2 : (0 : ℝ) < 2 ^ (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K) := by
    positivity
  have key : CMClassNumber.xiOne K * (Units.torsionOrder K : ℝ) =
      2 ^ (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K) *
        ((classNumber K : ℝ) * Units.regulator K) := by
    unfold CMClassNumber.xiOne
    field_simp
  have h := congrArg Real.log key
  rw [Real.log_mul (CMClassNumber.xiOne_pos K).ne' hw.ne', Real.log_mul h2.ne' (mul_pos hh hR).ne',
    Real.log_pow] at h
  push_cast at h
  linarith

/-- The residue of `ζ_K` at `s = 1` in logarithmic form:
`log κ_K = log ξ_K(1) + r₂ log π - g_K`. -/
theorem log_residue :
    Real.log (dedekindZeta_residue K) =
      Real.log (CMClassNumber.xiOne K) + (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log Real.pi -
        genus K := by
  have hR := Units.regulator_pos K
  have hw : (0 : ℝ) < Units.torsionOrder K := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  have hh : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
  have hd : (0 : ℝ) < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hpi : (0 : ℝ) < Real.pi ^ InfinitePlace.nrComplexPlaces K := by positivity
  have key : dedekindZeta_residue K * Real.sqrt |(discr K : ℝ)| =
      CMClassNumber.xiOne K * Real.pi ^ InfinitePlace.nrComplexPlaces K := by
    rw [dedekindZeta_residue_def]
    unfold CMClassNumber.xiOne
    rw [mul_pow, pow_add]
    field_simp
  have h := congrArg Real.log key
  rw [Real.log_mul (dedekindZeta_residue_pos K).ne' hd.ne',
    Real.log_mul (CMClassNumber.xiOne_pos K).ne' hpi.ne', Real.log_pow] at h
  unfold genus
  linarith

end finite

/-- Squeeze along two parameters: if `x j` is eventually between `Lj σ j` and `Uj σ j` for every
`σ > 1`, these tend to `L σ` and `U σ` as `j → ∞`, and `L σ, U σ → ℓ` as `σ → 1⁺`, then `x j → ℓ`. -/
theorem tendsto_of_sandwich {x : ℕ → ℝ} {Lj Uj : ℝ → ℕ → ℝ} {L U : ℝ → ℝ} {ℓ : ℝ}
    (hle : ∀ σ : ℝ, 1 < σ → ∀ᶠ j in atTop, Lj σ j ≤ x j ∧ x j ≤ Uj σ j)
    (hL : ∀ σ : ℝ, 1 < σ → Tendsto (Lj σ) atTop (𝓝 (L σ)))
    (hU : ∀ σ : ℝ, 1 < σ → Tendsto (Uj σ) atTop (𝓝 (U σ)))
    (hL1 : Tendsto L (𝓝[>] 1) (𝓝 ℓ)) (hU1 : Tendsto U (𝓝[>] 1) (𝓝 ℓ)) :
    Tendsto x atTop (𝓝 ℓ) := by
  have hmem : ∀ᶠ σ : ℝ in 𝓝[>] 1, 1 < σ := self_mem_nhdsWithin
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨σ, hσa, hσ⟩ := ((hL1.eventually (lt_mem_nhds ha)).and hmem).exists
    filter_upwards [(hL σ hσ).eventually (lt_mem_nhds hσa), hle σ hσ] with j hj hj2
    exact lt_of_lt_of_le hj hj2.1
  · intro b hb
    obtain ⟨σ, hσb, hσ⟩ := ((hU1.eventually (gt_mem_nhds hb)).and hmem).exists
    filter_upwards [(hU σ hσ).eventually (gt_mem_nhds hσb), hle σ hσ] with j hj hj2
    exact lt_of_le_of_lt hj2.2 hj

section family
variable {K : ℕ → Type} [∀ j, Field (K j)] [∀ j, NumberField (K j)]

/-- **Core limit.** Along an asymptotically exact family of number fields satisfying GRH,
`log ξ_{K_j}(1) / g_j → 1 - φ_ℂ log π + lim_{σ→1⁺} lim_j log ζ_{K_j}(σ)/g_j`.
The inputs `hT`, `hT1` and the five `σ → 1⁺` limits are supplied in `Main.lean`. -/
theorem tendsto_log_xiOne_div_genus (hGRH : ∀ j, ZetaGRH (K j)) {φR φC : ℝ} {φ : ℕ → ℝ}
    (h : IsAsymptoticallyExact K φR φC φ) (T : ℝ → ℝ)
    (hT : ∀ σ : ℝ, 1 < σ →
      Tendsto (fun j => Real.log (CMClassNumber.zetaR (K j) σ) / genus (K j)) atTop (𝓝 (T σ)))
    {T1 : ℝ} (hT1 : Tendsto T (𝓝[>] 1) (𝓝 T1))
    (hlgR : Tendsto CMClassNumber.lgR (𝓝[>] 1) (𝓝 0))
    (hlgC : Tendsto CMClassNumber.lgC (𝓝[>] 1) (𝓝 (-Real.log Real.pi)))
    (hlam : Tendsto lam (𝓝[>] 1) (𝓝 0))
    (hlamR : Tendsto (fun σ => lam σ * CMClassNumber.psiR σ) (𝓝[>] 1) (𝓝 0))
    (hlamC : Tendsto (fun σ => lam σ * CMClassNumber.psiC σ) (𝓝[>] 1) (𝓝 0)) :
    Tendsto (fun j => Real.log (CMClassNumber.xiOne (K j)) / genus (K j)) atTop
      (𝓝 (1 - φC * Real.log Real.pi + T1)) := by
  have hinv : Tendsto (fun j => (genus (K j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h.genus_tendsto
  have hpos : ∀ᶠ j in atTop, 0 < genus (K j) := h.genus_tendsto.eventually_gt_atTop 0
  set r1 : ℕ → ℝ := fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) / genus (K j) with hr1
  set r2 : ℕ → ℝ := fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) / genus (K j) with hr2
  let Uj : ℝ → ℕ → ℝ := fun σ j => (Real.log σ + Real.log (σ - 1)) * (genus (K j))⁻¹ + σ +
    r1 j * CMClassNumber.lgR σ + r2 j * CMClassNumber.lgC σ +
    Real.log (CMClassNumber.zetaR (K j) σ) / genus (K j)
  let Vj : ℝ → ℕ → ℝ := fun σ j => lam σ * (1 / σ + 1 / (σ - 1)) * (genus (K j))⁻¹ + lam σ +
    r1 j * (lam σ * CMClassNumber.psiR σ) + r2 j * (lam σ * CMClassNumber.psiC σ)
  let U : ℝ → ℝ := fun σ => σ + φR * CMClassNumber.lgR σ + φC * CMClassNumber.lgC σ + T σ
  let V : ℝ → ℝ := fun σ => lam σ + φR * (lam σ * CMClassNumber.psiR σ) +
    φC * (lam σ * CMClassNumber.psiC σ)
  have hUj : ∀ σ : ℝ, 1 < σ → Tendsto (Uj σ) atTop (𝓝 (U σ)) := by
    intro σ hσ
    have := ((((hinv.const_mul (Real.log σ + Real.log (σ - 1))).add
      (tendsto_const_nhds (x := σ))).add (h.real.mul_const (CMClassNumber.lgR σ))).add
      (h.complex.mul_const (CMClassNumber.lgC σ))).add (hT σ hσ)
    convert this using 2
    simp only [U]
    ring
  have hVj : ∀ σ : ℝ, 1 < σ → Tendsto (Vj σ) atTop (𝓝 (V σ)) := by
    intro σ _
    have := (((hinv.const_mul (lam σ * (1 / σ + 1 / (σ - 1)))).add
      (tendsto_const_nhds (x := lam σ))).add
      (h.real.mul_const (lam σ * CMClassNumber.psiR σ))).add
      (h.complex.mul_const (lam σ * CMClassNumber.psiC σ))
    convert this using 2
    simp only [V]
    ring
  have hid : Tendsto (fun σ : ℝ => σ) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hU1 : Tendsto U (𝓝[>] 1) (𝓝 (1 - φC * Real.log Real.pi + T1)) := by
    have := ((hid.add (hlgR.const_mul φR)).add (hlgC.const_mul φC)).add hT1
    convert this using 2
    ring
  have hV1 : Tendsto V (𝓝[>] 1) (𝓝 0) := by
    have := (hlam.add (hlamR.const_mul φR)).add (hlamC.const_mul φC)
    convert this using 2
    ring
  refine tendsto_of_sandwich (Lj := fun σ j => Uj σ j - Vj σ j) (Uj := Uj)
    (L := fun σ => U σ - V σ) (U := U) ?_ (fun σ hσ => (hUj σ hσ).sub (hVj σ hσ)) hUj ?_ hU1
  · intro σ hσ
    filter_upwards [hpos] with j hj
    have hne : genus (K j) ≠ 0 := hj.ne'
    have hup := log_xiOne_le (K j) (hGRH j) hσ
    have hlo := le_log_xiOne (K j) (hGRH j) hσ
    have eU : Uj σ j = (Real.log σ + Real.log (σ - 1) + σ * genus (K j) +
        (InfinitePlace.nrRealPlaces (K j) : ℝ) * CMClassNumber.lgR σ +
        (InfinitePlace.nrComplexPlaces (K j) : ℝ) * CMClassNumber.lgC σ +
        Real.log (CMClassNumber.zetaR (K j) σ)) / genus (K j) := by
      simp only [Uj, hr1, hr2]
      field_simp
    have eV : Vj σ j = lam σ * (1 / σ + 1 / (σ - 1) + genus (K j) +
        (InfinitePlace.nrRealPlaces (K j) : ℝ) * CMClassNumber.psiR σ +
        (InfinitePlace.nrComplexPlaces (K j) : ℝ) * CMClassNumber.psiC σ) / genus (K j) := by
      simp only [Vj, hr1, hr2]
      field_simp
    constructor
    · rw [eU, eV, ← sub_div]
      exact div_le_div_of_nonneg_right hlo hj.le
    · rw [eU]
      exact div_le_div_of_nonneg_right hup hj.le
  · have := hU1.sub hV1
    simpa using this

end family

end BrauerSiegel
