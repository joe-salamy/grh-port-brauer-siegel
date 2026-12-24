module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.ZetaReal
public import ClaimProof.DedekindZetaZeroFree.LFunctions.Dedekind.PrimeIdealEulerProduct

@[expose] public section

/-!
# Sums over prime ideals

For real x > 1:  log ζ_K(x) = Σ_𝔭 -log(1 - N𝔭^{-x})  and  Z_K(x) = Σ_𝔭 log N𝔭 / (N𝔭^x - 1).

Route: the Euler product of ζ_K over prime ideals (DZ) gives the sum of logarithms on the real
axis; the series of logarithms is differentiated term by term (hasDerivAt_tsum_of_isPreconnected),
which identifies Z K x = -ζ_K'/ζ_K (x) with the prime sum. The target inequality is then the
sum of the termwise hypothesis over all primes.
-/

noncomputable section
open NumberField IsDedekindDomain
open DedekindZetaZeroFree.Odlyzko

namespace CMClassNumber.PrimeSumsB

/-! ### The local terms (pure real analysis) -/

/-- The local term -log (1 - q^{-x}) of log ζ_K. -/
def lf (q x : ℝ) : ℝ := -Real.log (1 - q ^ (-x))

theorem rpow_neg_le_half {q x : ℝ} (hq : 2 ≤ q) (hx : 1 ≤ x) : q ^ (-x) ≤ 1 / 2 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 : q ≤ q ^ x := Real.self_le_rpow_of_one_le (by linarith) hx
  rw [Real.rpow_neg hq0.le, one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

theorem lf_nonneg {q x : ℝ} (hq : 2 ≤ q) (hx : 1 ≤ x) : 0 ≤ lf q x := by
  unfold lf
  have h1 := rpow_neg_le_half hq hx
  have h2 : 0 < q ^ (-x) := Real.rpow_pos_of_pos (by linarith) _
  have : Real.log (1 - q ^ (-x)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

theorem lf_le {q x : ℝ} (hq : 2 ≤ q) (hx : 1 ≤ x) : lf q x ≤ 2 * q ^ (-x) := by
  unfold lf
  have h1 := rpow_neg_le_half hq hx
  have h2 : 0 < q ^ (-x) := Real.rpow_pos_of_pos (by linarith) _
  generalize q ^ (-x) = u at h1 h2 ⊢
  have hpos : 0 < 1 - u := by linarith
  have h3 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h3
  have hw : (1 - u)⁻¹ ≤ 2 := by
    rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hwu : (1 - u)⁻¹ * (1 - u) = 1 := inv_mul_cancel₀ hpos.ne'
  nlinarith [mul_le_mul_of_nonneg_right hw h2.le]

theorem zq_nonneg {q x : ℝ} (hq : 2 ≤ q) (hx : 0 < x) : 0 ≤ zq q x := by
  unfold zq
  have h1 := Real.one_lt_rpow (show 1 < q by linarith) hx
  exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)

theorem zq_anti {q x y : ℝ} (hq : 2 ≤ q) (hx : 0 < x) (hxy : x ≤ y) : zq q y ≤ zq q x := by
  unfold zq
  have h1 := Real.one_lt_rpow (show 1 < q by linarith) hx
  have h2 : q ^ x ≤ q ^ y := Real.rpow_le_rpow_of_exponent_le (by linarith) hxy
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) (by linarith)

theorem zq_le {q x : ℝ} (hq : 2 ≤ q) (hx : 1 < x) :
    zq q x ≤ 4 / (x - 1) * q ^ (-((x + 1) / 2)) := by
  unfold zq
  have hq0 : 0 < q := by linarith
  have hδ : 0 < (x - 1) / 2 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have h1 : Real.log q ≤ q ^ ((x - 1) / 2) / ((x - 1) / 2) := Real.log_le_rpow_div hq0.le hδ
  have h2 : 2 ≤ q ^ x := hq.trans (Real.self_le_rpow_of_one_le (by linarith) hx.le)
  have h3 : q ^ x / 2 ≤ q ^ x - 1 := by linarith
  have hqx : 0 < q ^ x := by linarith
  have h4 : q ^ (-((x + 1) / 2)) = q ^ ((x - 1) / 2) / q ^ x := by
    rw [← Real.rpow_sub hq0]
    congr 1
    ring
  rw [h4]
  generalize q ^ ((x - 1) / 2) = a at h1 ⊢
  generalize q ^ x = b at h2 h3 hqx ⊢
  calc Real.log q / (b - 1) ≤ Real.log q / (b / 2) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) h3
    _ ≤ (a / ((x - 1) / 2)) / (b / 2) := div_le_div_of_nonneg_right h1 (by positivity)
    _ = 4 / (x - 1) * (a / b) := by
        field_simp
        ring_nf

theorem lf_hasDerivAt {q x : ℝ} (hq : 2 ≤ q) (hx : 0 < x) :
    HasDerivAt (fun y => lf q y) (-zq q x) x := by
  have hq0 : 0 < q := by linarith
  have h0 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id' x).neg
  have h1 := h0.const_rpow hq0
  have hqx : 1 < q ^ x := Real.one_lt_rpow (by linarith) hx
  have hne : 1 - q ^ (-x) ≠ 0 := by
    rw [Real.rpow_neg hq0.le]
    have : (q ^ x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqx
    linarith
  have h2 : HasDerivAt (fun y : ℝ => 1 - q ^ (-y)) (0 - Real.log q * -1 * q ^ (-x)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub h1
  have h3 : HasDerivAt (fun y => -Real.log (1 - q ^ (-y)))
      (-((0 - Real.log q * -1 * q ^ (-x)) / (1 - q ^ (-x)))) x := (h2.log hne).neg
  show HasDerivAt (fun y => -Real.log (1 - q ^ (-y))) (-zq q x) x
  convert h3 using 1
  unfold zq
  rw [Real.rpow_neg hq0.le]
  generalize q ^ x = b at hqx
  have hb0 : b ≠ 0 := by linarith
  have hb1 : b - 1 ≠ 0 := by linarith
  have hb2 : 1 - b⁻¹ ≠ 0 := by
    have : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqx
    linarith
  field_simp
  ring

/-! ### Sums over the prime ideals of a number field -/

variable (K : Type) [Field K] [NumberField K]

theorem two_le_norm (P : HeightOneSpectrum (𝓞 K)) : (2 : ℝ) ≤ (primeIdealNorm K P : ℝ) := by
  exact_mod_cast one_lt_primeIdealNorm K P

theorem summable_norm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) => (primeIdealNorm K P : ℝ) ^ (-σ)) :=
  (summable_ideal_absNorm_rpow K hσ).comp_injective
    (i := fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) (fun _ _ h => HeightOneSpectrum.ext h)

theorem summable_lf {x : ℝ} (hx : 1 < x) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) => lf (primeIdealNorm K P) x) :=
  Summable.of_nonneg_of_le (fun P => lf_nonneg (two_le_norm K P) hx.le)
    (fun P => lf_le (two_le_norm K P) hx.le) ((summable_norm_rpow K hx).mul_left 2)

theorem summable_zq {x : ℝ} (hx : 1 < x) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) => zq (primeIdealNorm K P) x) :=
  Summable.of_nonneg_of_le (fun P => zq_nonneg (two_le_norm K P) (by linarith))
    (fun P => zq_le (two_le_norm K P) hx)
    ((summable_norm_rpow K (σ := (x + 1) / 2) (by linarith)).mul_left _)

theorem primeIdealFactor_ofReal (P : HeightOneSpectrum (𝓞 K)) {x : ℝ} (hx : 1 ≤ x) :
    primeIdealFactor K P (x : ℂ) = ((Real.exp (lf (primeIdealNorm K P) x) : ℝ) : ℂ) := by
  have hq := two_le_norm K P
  have h1 := rpow_neg_le_half hq hx
  have hpos : 0 < 1 - (primeIdealNorm K P : ℝ) ^ (-x) := by linarith
  have e : ((primeIdealNorm K P : ℕ) : ℂ) ^ (-(x : ℂ)) =
      (((primeIdealNorm K P : ℝ) ^ (-x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [lf, Real.exp_neg, Real.exp_log hpos]
  unfold primeIdealFactor localFactor inverseNormPower
  rw [e]
  push_cast
  rfl

/-- log ζ_K(x) = Σ_𝔭 -log (1 - N𝔭^{-x}) for real x > 1. -/
theorem hasSum_lf {x : ℝ} (hx : 1 < x) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) => lf (primeIdealNorm K P) x)
      (Real.log (zetaR K x)) := by
  have hs := (summable_lf K hx).hasSum
  have hp := (hs.rexp).map Complex.ofRealHom Complex.continuous_ofReal
  have he := dedekindZeta_primeIdeal_eulerProduct_hasProd K (s := (x : ℂ)) (by simpa using hx)
  have hfun : (fun P : HeightOneSpectrum (𝓞 K) => primeIdealFactor K P (x : ℂ)) =
      (Complex.ofRealHom ∘ (Real.exp ∘ fun P => lf (primeIdealNorm K P) x)) := by
    funext P
    exact primeIdealFactor_ofReal K P hx.le
  rw [hfun, dedekindZeta_ofReal K hx] at he
  have huniq := he.unique hp
  have h2 : zetaR K x =
      Real.exp (∑' P : HeightOneSpectrum (𝓞 K), lf (primeIdealNorm K P) x) := by
    exact Complex.ofReal_injective huniq
  have h3 : Real.log (zetaR K x) =
      ∑' P : HeightOneSpectrum (𝓞 K), lf (primeIdealNorm K P) x := by
    rw [h2, Real.log_exp]
  rw [h3]
  exact hs

/-- Z_K(x) = -ζ_K'(x)/ζ_K(x) = Σ_𝔭 log N𝔭 / (N𝔭^x - 1) for real x > 1. -/
theorem hasSum_zq {x : ℝ} (hx : 1 < x) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) => zq (primeIdealNorm K P) x) (Z K x) := by
  obtain ⟨x₀, h1, h2⟩ : ∃ x₀ : ℝ, 1 < x₀ ∧ x₀ < x := ⟨(1 + x) / 2, by linarith, by linarith⟩
  have hder : HasDerivAt
      (fun z => ∑' P : HeightOneSpectrum (𝓞 K), lf (primeIdealNorm K P) z)
      (∑' P : HeightOneSpectrum (𝓞 K), -zq (primeIdealNorm K P) x) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun P : HeightOneSpectrum (𝓞 K) => zq (primeIdealNorm K P) x₀) (t := Set.Ioi x₀)
      (g := fun (P : HeightOneSpectrum (𝓞 K)) z => lf (primeIdealNorm K P) z)
      (g' := fun (P : HeightOneSpectrum (𝓞 K)) z => -zq (primeIdealNorm K P) z) (y₀ := x)
      (summable_zq K h1) isOpen_Ioi isPreconnected_Ioi ?_ ?_ h2 (summable_lf K hx) h2
    · intro P y hy
      have hy' : x₀ < y := hy
      exact lf_hasDerivAt (two_le_norm K P) (by linarith)
    · intro P y hy
      have hy' : x₀ < y := hy
      rw [norm_neg, Real.norm_of_nonneg (zq_nonneg (two_le_norm K P) (by linarith))]
      exact zq_anti (two_le_norm K P) (by linarith) hy'.le
  have hev : (fun z => Real.log (zetaR K z)) =ᶠ[nhds x]
      (fun z => ∑' P : HeightOneSpectrum (𝓞 K), lf (primeIdealNorm K P) z) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact ((hasSum_lf K hz).tsum_eq).symm
  have hder2 := hder.congr_of_eventuallyEq hev
  have hz0 : zetaR K x ≠ 0 := by
    have := one_le_zetaR K hx
    linarith
  have hder3 := ((zetaR_differentiableAt K hx).hasDerivAt).log hz0
  have heq := hder3.unique hder2
  rw [tsum_neg] at heq
  have hZ : Z K x = ∑' P : HeightOneSpectrum (𝓞 K), zq (primeIdealNorm K P) x := by
    unfold Z
    rw [heq, neg_neg]
  rw [hZ]
  exact (summable_zq K hx).hasSum

/-- Summing a termwise inequality over all prime ideals. -/
theorem prime_sum_ineq {t₁ t₂ t₃ : ℝ} (h₁ : 1 < t₁) (h₂ : 1 < t₂) (h₃ : 1 < t₃) {A β₁ β₂ γ : ℝ}
    (hq : ∀ q : ℕ, 2 ≤ q →
      A * (-Real.log (1 - (q : ℝ) ^ (-t₃))) + γ * zq q t₃ + β₂ * zq q t₂ ≤ β₁ * zq q t₁) :
    A * Real.log (zetaR K t₃) + γ * Z K t₃ + β₂ * Z K t₂ ≤ β₁ * Z K t₁ := by
  have hL := (((hasSum_lf K h₃).mul_left A).add ((hasSum_zq K h₃).mul_left γ)).add
    ((hasSum_zq K h₂).mul_left β₂)
  have hR := (hasSum_zq K h₁).mul_left β₁
  exact hasSum_le (fun P => hq (primeIdealNorm K P) (one_lt_primeIdealNorm K P)) hL hR

end CMClassNumber.PrimeSumsB

end
