module

public import Mathlib

@[expose] public section

open NumberField Filter Topology

/-! Statement of record (Palomar's Challenge): the paper's theorem WITHOUT its RH/GRH/ERH hypothesis.
Mathlib imports only; theorems end in `:= by sorry`.

Tsfasman–Vlăduţ, *Infinite global fields and the generalized Brauer–Siegel theorem*
(Moscow Math. J. 2 (2002), arXiv:math/0205129), GRH Theorem 3.1 (the Basic Inequality) and
GRH Theorem 7.2 (the generalized Brauer–Siegel theorem), number field case. -/

namespace BrauerSiegel

/-- The genus `g_K = log √|d_K|` of a number field (Tsfasman–Vlăduţ). -/
noncomputable def genus (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log (Real.sqrt |(discr K : ℝ)|)

/-- `N_q(K)`: the number of prime ideals of `𝓞 K` of absolute norm `q`. -/
noncomputable def primeCount (K : Type) [Field K] [NumberField K] (q : ℕ) : ℕ :=
  Nat.card {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q}

/-- The local factor `-log(1 - q^{-σ})` of `log ζ_K(σ)` at a prime of norm `q`. -/
noncomputable def lf (q : ℕ) (σ : ℝ) : ℝ := -Real.log (1 - (q : ℝ) ^ (-σ))

/-- An asymptotically exact family of number fields (Tsfasman–Vlăduţ §1). -/
structure IsAsymptoticallyExact (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    (φR φC : ℝ) (φ : ℕ → ℝ) : Prop where
  genus_tendsto : Tendsto (fun j => genus (K j)) atTop atTop
  real : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) / genus (K j)) atTop (𝓝 φR)
  complex : Tendsto (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) / genus (K j)) atTop (𝓝 φC)
  prime : ∀ q : ℕ, Tendsto (fun j => (primeCount (K j) q : ℝ) / genus (K j)) atTop (𝓝 (φ q))

/-- The weight of `φ_ℝ` in the GRH Basic Inequality. -/
noncomputable def aR : ℝ :=
  Real.log (2 * Real.sqrt (2 * Real.pi)) + Real.pi / 4 + Real.eulerMascheroniConstant / 2

/-- The weight of `φ_ℂ` in the GRH Basic Inequality. -/
noncomputable def aC : ℝ := Real.log (8 * Real.pi) + Real.eulerMascheroniConstant

/-- **Basic Inequality**, GRH Theorem 3.1 of Tsfasman–Vlăduţ, unconditionally. -/
theorem basicInequality_of_zetaGRH (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    {φR φC : ℝ} {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K φR φC φ) :
    Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1)) ∧
    ∑' q : ℕ, φ q * Real.log q / (Real.sqrt q - 1) + φR * aR + φC * aC ≤ 1 := by
  sorry

/-- **Generalized Brauer–Siegel theorem**, GRH Theorem 7.2 of Tsfasman–Vlăduţ, unconditionally. -/
theorem brauerSiegel_of_zetaGRH (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    {φR φC : ℝ} {φ : ℕ → ℝ} (h : IsAsymptoticallyExact K φR φC φ) :
    Summable (fun q : ℕ => φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1))) ∧
    Tendsto (fun j => Real.log (classNumber (K j) * Units.regulator (K j)) / genus (K j)) atTop
      (𝓝 (1 + ∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1))
        - φR * Real.log 2 - φC * Real.log (2 * Real.pi))) ∧
    Tendsto (fun j => Real.log (dedekindZeta_residue (K j)) / genus (K j)) atTop
      (𝓝 (∑' q : ℕ, φ q * Real.log ((q : ℝ) / ((q : ℝ) - 1)))) := by
  sorry

end BrauerSiegel
