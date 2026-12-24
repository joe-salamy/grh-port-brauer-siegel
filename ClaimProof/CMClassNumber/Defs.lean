module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.

Changed by Touko Ursin on 2026-11-30: `import CMClassNumber.Upstream` is replaced
by `import BrauerSiegel.Upstream`.
-/
public import ClaimProof.BrauerSiegel.Upstream
public import ClaimProof.DedekindZetaZeroFree.LFunctions.Hecke.FunctionalEquation.Principal
public import ClaimProof.DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaPairMellin
public import ClaimProof.DedekindZetaZeroFree.Theta.Inversion.MixedPairGlobalSelfDuality
public import ClaimProof.DedekindZetaZeroFree.Theta.Profiles.MixedPairExponentialTails

@[expose] public section

/-!
# Shared definitions
-/

noncomputable section
open NumberField

namespace CMClassNumber

section
variable (K : Type) [Field K] [NumberField K]

/-- The pole-removed Dedekind zeta function `(s - 1) ζ_K(s)`, in upstream's normal form. -/
def zetaStar : ℂ → ℂ :=
  New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1))

/-- GRH for `ζ_K`, exactly in the shape of the upstream theorems. -/
def ZetaGRH : Prop := ∀ ρ : ℂ, 1 / 2 < ρ.re → zetaStar K ρ ≠ 0

/-- The self-dual theta pair of `K` from DedekindZetaZeroFree. -/
def thetaPair : WeakFEPair ℂ := DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K

/-- The entire completed zeta `ξ_K(s) = s (s-1) |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} ζ_K(s)`. -/
def xi : ℂ → ℂ := DedekindZetaZeroFree.Hecke.poleCleared (thetaPair K)

/-- `ξ_K` on the real line. -/
def xiR (x : ℝ) : ℝ := (xi K (x : ℂ)).re

/-- The logarithmic derivative of `ξ_K` on the real line. -/
def S (x : ℝ) : ℝ := deriv (xiR K) x / xiR K x

/-- `ζ_K` on the real line (meaningful for `x > 1`). -/
def zetaR (x : ℝ) : ℝ := (dedekindZeta K (x : ℂ)).re

/-- `g_K = (1/2) log |d_K|`. -/
def g : ℝ := Real.log |(discr K : ℝ)| / 2

/-- `Z_K(x) = -ζ_K'(x)/ζ_K(x)` on the real line (meaningful for `x > 1`). -/
def Z (x : ℝ) : ℝ := -(deriv (zetaR K) x / zetaR K x)

/-- The value `ξ_K(1) = 2^{r₁+r₂} h_K R_K / w_K`. -/
def xiOne : ℝ :=
  2 ^ (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K) * Units.regulator K /
    Units.torsionOrder K * classNumber K

end

/-- Real digamma function `ψ = Γ'/Γ`. -/
def dg (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

/-- `log Γ_ℝ(x)`, `Γ_ℝ(x) = π^{-x/2} Γ(x/2)`. -/
def lgR (x : ℝ) : ℝ := -(x / 2) * Real.log Real.pi + Real.log (Real.Gamma (x / 2))

/-- `(log Γ_ℝ)'(x)`. -/
def psiR (x : ℝ) : ℝ := -(Real.log Real.pi) / 2 + dg (x / 2) / 2

/-- `log Γ_ℂ(x)`, `Γ_ℂ(x) = 2 (2π)^{-x} Γ(x)`. -/
def lgC (x : ℝ) : ℝ := Real.log 2 - x * Real.log (2 * Real.pi) + Real.log (Real.Gamma x)

/-- `(log Γ_ℂ)'(x)`. -/
def psiC (x : ℝ) : ℝ := -Real.log (2 * Real.pi) + dg x

/-- The local term `log q / (q^x - 1)` of `-ζ'/ζ` at a prime of norm `q`. -/
def zq (q x : ℝ) : ℝ := Real.log q / (q ^ x - 1)

/-- Free parameters of the final inequality. -/
structure Params where
  σ : ℝ
  σ' : ℝ
  τ₁ : ℝ
  τ₂ : ℝ
  b : ℝ

namespace Params
variable (p : Params)

def lam : ℝ := (p.σ - 1 / 2) * Real.log (2 * p.σ - 1)
def c' : ℝ := p.σ' * (p.σ' - 1) / (2 * p.σ' - 1)
def a : ℝ := 2 * (p.σ - p.lam) - (p.σ' - p.c')
def a' : ℝ := p.b * (p.τ₂ - p.τ₁)
def eps : ℝ := min (p.σ - p.lam) ((p.a - p.a') / 2)
/-- per-degree margin -/
def M : ℝ := -Real.log 2 + (lgC p.σ - p.lam * psiC p.σ) - (lgR p.σ' - p.c' * psiR p.σ') +
  p.b * ((p.τ₁ - 1 / 2) * psiR p.τ₂ - (p.τ₂ - 1 / 2) * psiR p.τ₁)
/-- the absolute constant -/
def C₀ : ℝ := -Real.log 2 -
  (Real.log p.σ + Real.log (p.σ - 1) - p.lam * (1 / p.σ + 1 / (p.σ - 1))) +
  (Real.log p.σ' + Real.log (p.σ' - 1) - p.c' * (1 / p.σ' + 1 / (p.σ' - 1))) +
  p.b * ((p.τ₂ - 1 / 2) * (1 / p.τ₁ + 1 / (p.τ₁ - 1)) - (p.τ₁ - 1 / 2) * (1 / p.τ₂ + 1 / (p.τ₂ - 1)))

structure Valid : Prop where
  hσ : 1 < p.σ
  hσ' : 1 < p.σ'
  hτ₁ : 1 < p.τ₁
  hτ : p.τ₁ < p.τ₂
  hb : 0 ≤ p.b
  hM : 0 ≤ p.M
  heps : 0 < p.eps
  hprime : ∀ q : ℕ, 2 ≤ q →
    -Real.log (1 - (q : ℝ) ^ (-p.σ')) + p.c' * zq q p.σ' + p.b * (p.τ₁ - 1 / 2) * zq q p.τ₂ ≤
      p.b * (p.τ₂ - 1 / 2) * zq q p.τ₁

end Params

/-- The relative class number `h⁻(K) = h(K) / h(K⁺)` of a CM field, as a real number. -/
def hMinus (K : Type) [Field K] [NumberField K] [IsCMField K] : ℝ :=
  (classNumber K : ℝ) / (classNumber (maximalRealSubfield K) : ℝ)

end CMClassNumber
