module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# Definitions for a general zero-free half-plane `Re s > θ`

Everything in the GRH argument only uses that `ξ_K` has no zeros in `Re s > 1/2`.  The same
argument runs with any zero-free half-plane `Re s > θ`, `1/2 ≤ θ < 1`; the Harnack inequalities
are then centred at `θ` instead of `1/2`.
-/

noncomputable section
open NumberField

namespace CMClassNumber

/-- `ξ_K` has no zeros in the half-plane `Re s > θ`. -/
def XiZeroFree (θ : ℝ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ s : ℂ, θ < s.re → xi K s ≠ 0

/-- Harnack weight (upper integrated bound from `1` to `σ`, centre `θ`). -/
def lamT (θ σ : ℝ) : ℝ := (σ - θ) * Real.log ((σ - θ) / (1 - θ))

/-- Harnack weight (lower integrated bound from `1` to `σ`, centre `θ`). -/
def cT (θ σ : ℝ) : ℝ := ((σ - θ) ^ 2 - (1 - θ) ^ 2) / (2 * (σ - θ))

/-- Per-degree constant of the degree-dependent bound. -/
def kappaT (θ σ σ' : ℝ) : ℝ :=
  Real.log 2 - (lgC σ - lamT θ σ * psiC σ) + (lgR σ' - cT θ σ' * psiR σ') +
    Real.log (σ' / (σ' - 1)) + cT θ σ' / (σ' - 1)

/-- Absolute constant of the degree-dependent bound. -/
def CT (θ σ σ' : ℝ) : ℝ :=
  -Real.log 2 - (Real.log σ + Real.log (σ - 1) - lamT θ σ * (1 / σ + 1 / (σ - 1))) +
    (Real.log σ' + Real.log (σ' - 1) - cT θ σ' * (1 / σ' + 1 / (σ' - 1)))

/-- At `θ = 1/2` the weights are those of `Params`. -/
theorem lamT_half (p : Params) : lamT (1 / 2) p.σ = p.lam := by
  unfold lamT Params.lam
  congr 2
  ring

theorem cT_half (p : Params) (h : 1 < p.σ') : cT (1 / 2) p.σ' = p.c' := by
  unfold cT Params.c'
  have h1 : (2 * p.σ' - 1) ≠ 0 := by linarith
  have h2 : (2 * (p.σ' - 1 / 2)) ≠ 0 := by linarith
  field_simp
  ring

end CMClassNumber
