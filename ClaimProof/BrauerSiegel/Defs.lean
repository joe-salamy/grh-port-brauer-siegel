module

/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
public import ClaimProof.CMClassNumber.XiHarnack
public import ClaimProof.CMClassNumber.PrimeSumsA
public import ClaimProof.CMClassNumber.ZetaCompareA
public import ClaimProof.CMClassNumber.CMFormula
public import ClaimProof.CMClassNumber.DigammaTools

@[expose] public section

/-!
# Shared definitions

Notation of Tsfasman–Vlăduţ, *Infinite global fields and the generalized Brauer–Siegel theorem*
(Moscow Math. J. 2 (2002), arXiv:math/0205129), §1:

* `genus K = log √|d_K|` (the "genus" `g_K` of a number field);
* `primeCount K q = N_q(K)`, the number of prime ideals of `𝓞 K` of absolute norm `q`;
* `IsAsymptoticallyExact K φR φC φ`: the family `K 0, K 1, …` has `g → ∞` and the limits
  `φ_ℝ = lim r₁/g`, `φ_ℂ = lim r₂/g`, `φ_q = lim N_q/g` exist;
* `ZetaGRH K`: GRH for `ζ_K`, in the form of the upstream theorems;
* `lf q σ = -log(1 - q^{-σ})`, the local factor of `log ζ_K(σ)`; `lf q 1 = log(q/(q-1))`.
-/

noncomputable section
open NumberField Filter Topology

namespace BrauerSiegel

/-- The weight of `φ_ℝ` in the GRH Basic Inequality: `log(2√(2π)) + π/4 + γ/2`. -/
def aR : ℝ := Real.log (2 * Real.sqrt (2 * Real.pi)) + Real.pi / 4 + Real.eulerMascheroniConstant / 2

section
variable (K : Type) [Field K] [NumberField K]

/-- The genus `g_K = log √|d_K|` of a number field (Tsfasman–Vlăduţ). -/
def genus : ℝ := Real.log (Real.sqrt |(discr K : ℝ)|)

/-- `N_q(K)`: the number of prime ideals of `𝓞 K` of absolute norm `q`. -/
def primeCount (q : ℕ) : ℕ :=
  Nat.card {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q}

/-- GRH for `ζ_K`, exactly in the shape of the conclusions of the upstream theorems
`LiteratureERH.totallyReal_poleRemovedZeta` and `LiteratureERH.cm_poleRemovedZeta`:
the entire function `(s - 1) ζ_K(s)` has no zeros with `Re s > 1/2`. -/
def ZetaGRH : Prop :=
  ∀ ρ : ℂ, 1 / 2 < ρ.re →
    New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0

end

/-- The local factor `-log(1 - q^{-σ})` of `log ζ_K(σ)` at a prime of norm `q`.
(It is `0` for `q = 0` and `q = 1`.) -/
def lf (q : ℕ) (σ : ℝ) : ℝ := -Real.log (1 - (q : ℝ) ^ (-σ))

/-- `lam σ = (σ - 1/2) log(2σ - 1)`: the Harnack weight in `log ξ(σ) - log ξ(1) ≤ lam σ · ξ'/ξ(σ)`. -/
def lam (σ : ℝ) : ℝ := (σ - 1 / 2) * Real.log (2 * σ - 1)

/-- An **asymptotically exact family** of number fields (Tsfasman–Vlăduţ §1), with its invariants
`φ_ℝ`, `φ_ℂ` and `φ_q` (`q` a natural number; `φ_q = 0` unless `q` is a prime power):
the genus tends to infinity and `r₁/g → φ_ℝ`, `r₂/g → φ_ℂ`, `N_q/g → φ_q` for every `q`.

Tsfasman–Vlăduţ take the fields pairwise non-isomorphic, which forces `g → ∞` (Hermite); here
`g → ∞` itself is the hypothesis, which is more general. -/
structure IsAsymptoticallyExact (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    (φR φC : ℝ) (φ : ℕ → ℝ) : Prop where
  genus_tendsto : Tendsto (fun j => genus (K j)) atTop atTop
  real : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) / genus (K j)) atTop (𝓝 φR)
  complex : Tendsto (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) / genus (K j)) atTop (𝓝 φC)
  prime : ∀ q : ℕ, Tendsto (fun j => (primeCount (K j) q : ℝ) / genus (K j)) atTop (𝓝 (φ q))


/-! ### Constants of the Basic Inequality and of GRH Theorem G -/

/-- The weight of `φ_ℂ` in the GRH Basic Inequality: `log(8π) + γ`. -/
def aC : ℝ := Real.log (8 * Real.pi) + Real.eulerMascheroniConstant

/-- `BS_lower = 1 - log 2π / (γ + log 8π) ≈ 0.5165` (GRH Theorem G). -/
def BSlower : ℝ := 1 - Real.log (2 * Real.pi) / (Real.eulerMascheroniConstant + Real.log (8 * Real.pi))

/-- `BS_upper ≈ 1.0938` (GRH Theorem G). -/
def BSupper : ℝ :=
  1 + (Real.log (3 / 2) + Real.log (5 / 4) + Real.log (7 / 6)) /
    (Real.eulerMascheroniConstant / 2 + Real.pi / 4 + Real.log (2 * Real.sqrt (2 * Real.pi))
      + Real.log 2 / (Real.sqrt 2 - 1) + Real.log 3 / (Real.sqrt 3 - 1)
      + Real.log 5 / (Real.sqrt 5 - 1) + Real.log 7 / (Real.sqrt 7 - 1))

/-- `κ_upper ≈ 0.2164` (GRH Theorem G). -/
def kappaUpper : ℝ :=
  (Real.log 2 + Real.log (3 / 2)) /
    (Real.eulerMascheroniConstant / 2 + Real.log (2 * Real.sqrt (2 * Real.pi))
      + Real.log 2 / (Real.sqrt 2 - 1) + Real.log 3 / (Real.sqrt 3 - 1))

/-- `BS_{ℝ,lower} = 1 - log 2 / (γ/2 + π/4 + log 2√(2π)) ≈ 0.7419` (GRH Theorem 8.1, totally real
families). -/
def BSRlower : ℝ :=
  1 - Real.log 2 /
    (Real.eulerMascheroniConstant / 2 + Real.pi / 4 + Real.log (2 * Real.sqrt (2 * Real.pi)))

/-- `κ_{ℝ,upper} ≈ 0.1874` (GRH Theorem 8.1, totally real families). -/
def kappaRupper : ℝ :=
  (Real.log 2 + Real.log (3 / 2)) /
    (Real.eulerMascheroniConstant / 2 + Real.log (2 * Real.sqrt (2 * Real.pi)) + Real.pi / 4
      + Real.log 2 / (Real.sqrt 2 - 1) + Real.log 3 / (Real.sqrt 3 - 1))

/-- `BS_{ℂ,upper} ≈ 1.0764` (GRH Theorem 8.1, totally complex families); the sums are over the
primes `p ≤ 13`. -/
def BSCupper : ℝ :=
  1 + (Real.log 2 + Real.log (3 / 2) + Real.log (5 / 4) + Real.log (7 / 6) + Real.log (11 / 10)
        + Real.log (13 / 12) - Real.log (2 * Real.pi) / 2) /
    (Real.eulerMascheroniConstant / 2 + Real.log (2 * Real.sqrt (2 * Real.pi))
      + Real.log 2 / (Real.sqrt 2 - 1) + Real.log 3 / (Real.sqrt 3 - 1)
      + Real.log 5 / (Real.sqrt 5 - 1) + Real.log 7 / (Real.sqrt 7 - 1)
      + Real.log 11 / (Real.sqrt 11 - 1) + Real.log 13 / (Real.sqrt 13 - 1))

/-- The elementary constraints satisfied by the invariants of any asymptotically exact family:
non-negativity, `φ_q = 0` unless `q` is a prime power, and for every prime `p`
`∑_{m ≥ 1} m φ_{p^m} ≤ φ_ℝ + 2 φ_ℂ` (stated for all finite partial sums). -/
structure LocalConstraints (φR φC : ℝ) (φ : ℕ → ℝ) : Prop where
  phiR_nonneg : 0 ≤ φR
  phiC_nonneg : 0 ≤ φC
  phi_nonneg : ∀ q : ℕ, 0 ≤ φ q
  phi_eq_zero : ∀ q : ℕ, ¬ IsPrimePow q → φ q = 0
  sum_le : ∀ p : ℕ, p.Prime → ∀ M : ℕ,
    ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * φ (p ^ (m + 1)) ≤ φR + 2 * φC

section
variable (K : Type) [Field K] [NumberField K]

theorem genus_eq : genus K = Real.log |(discr K : ℝ)| / 2 := by
  unfold genus
  rw [Real.log_sqrt (abs_nonneg _)]

theorem genus_eq_g : genus K = CMClassNumber.g K := genus_eq K

theorem zetaGRH_iff_cm : ZetaGRH K ↔ CMClassNumber.ZetaGRH K := Iff.rfl

theorem genus_nonneg : 0 ≤ genus K := by
  rw [genus_eq]
  have h1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero K)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := Int.cast_le.mpr h
    simpa using h'
  have := Real.log_nonneg h1
  linarith

end

end BrauerSiegel
