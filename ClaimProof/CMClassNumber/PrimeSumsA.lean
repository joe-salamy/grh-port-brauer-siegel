module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs
public import ClaimProof.DedekindZetaZeroFree.LFunctions.Dedekind.PrimeIdealEulerProduct

@[expose] public section

/-!
# Prime sums for `log ζ_K` and `Z_K = -ζ_K'/ζ_K` on the real axis

From DZ's Euler product `dedekindZeta_primeIdeal_eulerProduct_hasProd` we get, for real `x > 1`,
`log ζ_K(x) = Σ_𝔭 -log(1 - N𝔭^{-x})` and, differentiating termwise, `Z_K(x) = Σ_𝔭 zq (N𝔭) x`.
Summing a termwise inequality over the primes gives `prime_sum_ineq`.
-/

noncomputable section
open NumberField IsDedekindDomain

namespace CMClassNumber.PrimeSumsA

/-! ## Local estimates -/

theorem rpow_neg_le_half {q x : ℝ} (hq : 2 ≤ q) (hx : 1 ≤ x) : q ^ (-x) ≤ 1 / 2 := by
  calc q ^ (-x) ≤ q ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = q⁻¹ := Real.rpow_neg_one q
    _ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hq

theorem neg_log_one_sub_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    0 ≤ -Real.log (1 - u) := by
  rw [neg_nonneg]
  exact Real.log_nonpos (by linarith) (by linarith)

theorem neg_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ 1 - 2 * u)]
  linarith

theorem zq_nonneg {q y : ℝ} (hq : 1 ≤ q) (hy : 0 ≤ y) : 0 ≤ zq q y :=
  div_nonneg (Real.log_nonneg hq) (sub_nonneg.mpr (Real.one_le_rpow hq hy))

theorem zq_le {q σ ε y : ℝ} (hq : 2 ≤ q) (hσ : 1 ≤ σ) (hε : 0 < ε) (hy : σ + ε ≤ y) :
    zq q y ≤ 2 / ε * q ^ (-σ) := by
  have hq0 : 0 < q := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hqy : 2 ≤ q ^ y := by
    calc (2 : ℝ) ≤ q := hq
      _ = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ ≤ q ^ y := Real.rpow_le_rpow_of_exponent_le (by linarith) hy1
  have hlog : Real.log q ≤ q ^ ε / ε := Real.log_le_rpow_div hq0.le hε
  have hden : 0 < q ^ y - 1 := by linarith
  have h3 : q ^ ε ≤ q ^ (-σ) * q ^ y := by
    rw [← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h4 : q ^ y ≤ 2 * (q ^ y - 1) := by linarith
  have hσpos : 0 < q ^ (-σ) := Real.rpow_pos_of_pos hq0 _
  unfold zq
  rw [div_le_iff₀ hden]
  calc Real.log q ≤ q ^ ε / ε := hlog
    _ ≤ (q ^ (-σ) * q ^ y) / ε := by gcongr
    _ ≤ (q ^ (-σ) * (2 * (q ^ y - 1))) / ε := by gcongr
    _ = 2 / ε * q ^ (-σ) * (q ^ y - 1) := by ring

theorem hasDerivAt_neg_log {q : ℝ} (hq : 1 < q) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => -Real.log (1 - q ^ (-y))) (-zq q y) y := by
  have hq0 : 0 < q := by linarith
  have h1 : HasDerivAt (fun y : ℝ => q ^ (-y)) (Real.log q * (-1) * q ^ (-y)) y :=
    (hasDerivAt_neg' y).const_rpow hq0
  have hlt : q ^ (-y) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hne : 1 - q ^ (-y) ≠ 0 := by linarith
  have h2 := ((h1.const_sub 1).log hne).neg
  convert h2 using 1
  unfold zq
  have hqy : 0 < q ^ y := Real.rpow_pos_of_pos hq0 y
  have hqy1 : q ^ y - 1 ≠ 0 := by
    have := Real.one_lt_rpow hq hy
    linarith
  rw [Real.rpow_neg hq0.le] at hne ⊢
  have hqy0 : q ^ y ≠ 0 := hqy.ne'
  have hne' : q ^ y - 1 ≠ 0 := hqy1
  field_simp

/-! ## Sums over the primes of `K` -/

section
variable (K : Type) [Field K] [NumberField K]

theorem two_le_absNorm (P : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm P.asIdeal :=
  DedekindZetaZeroFree.Odlyzko.one_lt_primeIdealNorm K P

theorem two_le_norm (P : HeightOneSpectrum (𝓞 K)) : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
  exact_mod_cast two_le_absNorm K P

theorem summable_norm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)) :=
  (DedekindZetaZeroFree.Odlyzko.summable_ideal_absNorm_rpow K hσ).comp_injective
    HeightOneSpectrum.asIdeal_injective

theorem summable_neg_log {x : ℝ} (hx : 1 < x) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) =>
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-x))) := by
  refine Summable.of_nonneg_of_le (fun P => ?_) (fun P => ?_)
    ((summable_norm_rpow K hx).mul_left 2)
  · exact neg_log_one_sub_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (rpow_neg_le_half (two_le_norm K P) hx.le)
  · exact neg_log_one_sub_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (rpow_neg_le_half (two_le_norm K P) hx.le)

theorem primeIdealFactor_ofReal (P : HeightOneSpectrum (𝓞 K)) {x : ℝ} (hx : 1 ≤ x) :
    DedekindZetaZeroFree.Odlyzko.primeIdealFactor K P (x : ℂ) =
      ((Real.exp (-Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-x))) : ℝ) : ℂ) := by
  have hhalf := rpow_neg_le_half (two_le_norm K P) hx
  have hpos : 0 < 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-x) := by linarith
  rw [Real.exp_neg, Real.exp_log hpos]
  unfold DedekindZetaZeroFree.Odlyzko.primeIdealFactor DedekindZetaZeroFree.Odlyzko.localFactor
    DedekindZetaZeroFree.Odlyzko.inverseNormPower DedekindZetaZeroFree.Odlyzko.primeIdealNorm
  rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rfl

/-- `ζ_K(x) = exp (Σ_𝔭 -log(1 - N𝔭^{-x}))` for real `x > 1`. -/
theorem zetaR_eq_exp {x : ℝ} (hx : 1 < x) :
    zetaR K x = Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-x))) := by
  have h1 := (summable_neg_log K hx).hasSum.rexp
  have h2 := h1.map Complex.ofRealHom Complex.continuous_ofReal
  have h3 := DedekindZetaZeroFree.Odlyzko.dedekindZeta_primeIdeal_eulerProduct_hasProd K
    (s := (x : ℂ)) (by simpa using hx)
  have h4 : (fun P : HeightOneSpectrum (𝓞 K) =>
      DedekindZetaZeroFree.Odlyzko.primeIdealFactor K P (x : ℂ)) =
      (Complex.ofRealHom ∘ (Real.exp ∘ fun P : HeightOneSpectrum (𝓞 K) =>
        -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-x)))) := by
    funext P
    exact primeIdealFactor_ofReal K P hx.le
  rw [h4] at h3
  have h5 := h3.unique h2
  unfold zetaR
  rw [h5]
  exact Complex.ofReal_re _

/-- `log ζ_K(x) = Σ_𝔭 -log(1 - N𝔭^{-x})` for real `x > 1`. -/
theorem hasSum_log_zetaR {x : ℝ} (hx : 1 < x) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) =>
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-x))) (Real.log (zetaR K x)) := by
  rw [zetaR_eq_exp K hx, Real.log_exp]
  exact (summable_neg_log K hx).hasSum

theorem summable_zq {x : ℝ} (hx : 1 < x) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) => zq (Ideal.absNorm P.asIdeal : ℝ) x) := by
  have hε : 0 < (x - 1) / 2 := by linarith
  refine Summable.of_nonneg_of_le (fun P => ?_) (fun P => ?_)
    ((summable_norm_rpow K (σ := 1 + (x - 1) / 2) (by linarith)).mul_left (2 / ((x - 1) / 2)))
  · exact zq_nonneg (by linarith [two_le_norm K P]) (by linarith)
  · exact zq_le (two_le_norm K P) (by linarith) hε (by linarith)

theorem hasDerivAt_tsum_neg_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => ∑' P : HeightOneSpectrum (𝓞 K),
        -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-y)))
      (∑' P : HeightOneSpectrum (𝓞 K), -zq (Ideal.absNorm P.asIdeal : ℝ) x) x := by
  have hε : 0 < (x - 1) / 3 := by linarith
  have hσ : 1 < 1 + (x - 1) / 3 := by linarith
  have hu : Summable (fun P : HeightOneSpectrum (𝓞 K) =>
      2 / ((x - 1) / 3) * (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + (x - 1) / 3))) :=
    (summable_norm_rpow K hσ).mul_left _
  have hx' : x ∈ Set.Ioi (1 + (x - 1) / 3 + (x - 1) / 3) := by
    show 1 + (x - 1) / 3 + (x - 1) / 3 < x
    linarith
  refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (g := fun (P : HeightOneSpectrum (𝓞 K)) (y : ℝ) =>
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-y)))
    (g' := fun (P : HeightOneSpectrum (𝓞 K)) (y : ℝ) => -zq (Ideal.absNorm P.asIdeal : ℝ) y)
    (y := x) (y₀ := x) hu isOpen_Ioi isPreconnected_Ioi
    (fun P y hy => ?_) (fun P y hy => ?_) hx' (summable_neg_log K hx) hx'
  · have hy' : 1 + (x - 1) / 3 + (x - 1) / 3 < y := hy
    exact hasDerivAt_neg_log (by linarith [two_le_norm K P]) (by linarith)
  · have hy' : 1 + (x - 1) / 3 + (x - 1) / 3 < y := hy
    rw [norm_neg, Real.norm_of_nonneg
      (zq_nonneg (by linarith [two_le_norm K P]) (by linarith))]
    exact zq_le (two_le_norm K P) hσ.le hε hy'.le

/-- `Z_K(x) = -ζ_K'(x)/ζ_K(x) = Σ_𝔭 log N𝔭 / (N𝔭^x - 1)` for real `x > 1`. -/
theorem hasSum_Z {x : ℝ} (hx : 1 < x) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) => zq (Ideal.absNorm P.asIdeal : ℝ) x) (Z K x) := by
  have hd := hasDerivAt_tsum_neg_log K hx
  have heq : zetaR K =ᶠ[nhds x] fun y : ℝ => Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-y))) := by
    filter_upwards [lt_mem_nhds hx] with y hy using zetaR_eq_exp K hy
  have hd2 := hd.exp.congr_of_eventuallyEq heq
  have hZ : Z K x = ∑' P : HeightOneSpectrum (𝓞 K), zq (Ideal.absNorm P.asIdeal : ℝ) x := by
    unfold Z
    rw [hd2.deriv, zetaR_eq_exp K hx, mul_div_cancel_left₀ _ (Real.exp_ne_zero _), tsum_neg,
      neg_neg]
  rw [hZ]
  exact (summable_zq K hx).hasSum

/-- Summing a termwise prime inequality over the primes of `K`. -/
theorem prime_sum_ineq {t₁ t₂ t₃ : ℝ} (h₁ : 1 < t₁) (h₂ : 1 < t₂) (h₃ : 1 < t₃) {A β₁ β₂ γ : ℝ}
    (hq : ∀ q : ℕ, 2 ≤ q →
      A * (-Real.log (1 - (q : ℝ) ^ (-t₃))) + γ * zq q t₃ + β₂ * zq q t₂ ≤ β₁ * zq q t₁) :
    A * Real.log (zetaR K t₃) + γ * Z K t₃ + β₂ * Z K t₂ ≤ β₁ * Z K t₁ := by
  have hL := (hasSum_log_zetaR K h₃).mul_left A
  have hs3 := (hasSum_Z K h₃).mul_left γ
  have hs2 := (hasSum_Z K h₂).mul_left β₂
  have hs1 := (hasSum_Z K h₁).mul_left β₁
  have key : ∀ P : HeightOneSpectrum (𝓞 K),
      A * (-Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-t₃))) +
        γ * zq (Ideal.absNorm P.asIdeal : ℝ) t₃ + β₂ * zq (Ideal.absNorm P.asIdeal : ℝ) t₂ ≤
      β₁ * zq (Ideal.absNorm P.asIdeal : ℝ) t₁ :=
    fun P => hq (Ideal.absNorm P.asIdeal) (two_le_absNorm K P)
  have hsum := (hL.add hs3).add hs2
  exact hasSum_le key hsum hs1

end

end CMClassNumber.PrimeSumsA
