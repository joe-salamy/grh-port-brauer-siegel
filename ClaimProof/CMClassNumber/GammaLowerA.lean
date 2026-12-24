module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs

@[expose] public section

/-!
# Lower bounds for the Gamma function and the archimedean factors

* norm_Gamma_ge: Γ(Re s) e^{-π|Im s|/2} ≤ |Γ(s)| for Re s ≥ 1 (Beta integral + reflection formula).
* exists_Gamma_factor_lower: |Γ_ℝ(s)^{r1} Γ_ℂ(s)^{r2}| ≥ exp(-C (1 + |s|)) on Re s ≥ 2.
-/

open Complex ComplexConjugate

namespace CMClassNumber.GammaLowerA

/-- |Γ(1+it)|² = πt / sinh(πt) for t ≠ 0. -/
lemma norm_sq_Gamma_one_add_mul_I {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (1 + t * I)‖ ^ 2 = Real.pi * t / Real.sinh (Real.pi * t) := by
  have hz : (t : ℂ) * I ≠ 0 := by simp [ht]
  have h1 : Complex.Gamma (1 + t * I) = t * I * Complex.Gamma (t * I) := by
    rw [add_comm, Complex.Gamma_add_one _ hz]
  have h2 : Complex.Gamma (1 - t * I) = conj (Complex.Gamma (1 + t * I)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [sub_eq_add_neg]
  have h3 := Complex.Gamma_mul_Gamma_one_sub (t * I)
  have h4 : Complex.sin (Real.pi * (t * I)) = Real.sinh (Real.pi * t) * I := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsinh : Real.sinh (Real.pi * t) ≠ 0 := by
    rw [Real.sinh_ne_zero]; exact mul_ne_zero Real.pi_ne_zero ht
  have hsinh' : (Real.sinh (Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast hsinh
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have h5 : ((‖Complex.Gamma (1 + t * I)‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← h2, h1, mul_assoc, h3, h4]
    push_cast
    field_simp
  exact_mod_cast h5

lemma exp_neg_le_div_sinh {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ u / Real.sinh u := by
  have hs : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu
  rw [le_div_iff₀ hs, Real.sinh_eq]
  have h1 := Real.add_one_le_exp (-u + -u)
  rw [Real.exp_add] at h1
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- |Γ(1+it)| ≥ e^{-π|t|/2}. -/
lemma exp_le_norm_Gamma_one_add_mul_I (t : ℝ) :
    Real.exp (-(Real.pi / 2) * |t|) ≤ ‖Complex.Gamma (1 + t * I)‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Complex.Gamma_one]
  have habs : 0 < |t| := abs_pos.2 ht
  have hu : 0 < Real.pi * |t| := mul_pos Real.pi_pos habs
  have h1 := exp_neg_le_div_sinh hu
  have h2 : Real.pi * |t| / Real.sinh (Real.pi * |t|) = Real.pi * t / Real.sinh (Real.pi * t) := by
    rcases lt_or_gt_of_ne ht with h | h
    · rw [abs_of_neg h, mul_neg, Real.sinh_neg, neg_div_neg_eq]
    · rw [abs_of_pos h]
  rw [h2, ← norm_sq_Gamma_one_add_mul_I ht] at h1
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  refine le_trans (le_of_eq ?_) h1
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The Beta integral bound |B(a, 1+it)| ≤ 1/a for real a > 0. -/
lemma norm_betaIntegral_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖Complex.betaIntegral (a : ℂ) (1 + t * I)‖ ≤ 1 / a := by
  have hint : IntervalIntegrable (fun y : ℝ => y ^ (a - 1)) MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval : ∫ y in (0 : ℝ)..1, y ^ (a - 1) = 1 / a := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow ha.ne']
  rw [← hval, Complex.betaIntegral]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint
  refine Filter.Eventually.of_forall fun y hy => ?_
  have hy0 : 0 < y := hy.1
  have hy1 : 0 ≤ 1 - y := sub_nonneg.2 hy.2
  rw [norm_mul]
  have e1 : ‖(y : ℂ) ^ ((a : ℂ) - 1)‖ = y ^ (a - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
  have e2 : ‖(1 - (y : ℂ)) ^ ((1 : ℂ) + t * I - 1)‖ ≤ 1 := by
    have hc : (1 - (y : ℂ)) = ((1 - y : ℝ) : ℂ) := by push_cast; rfl
    refine (Complex.norm_cpow_le _ _).trans ?_
    rw [hc, Complex.arg_ofReal_of_nonneg hy1]
    simp
  rw [e1]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hy0.le _) e2

theorem norm_Gamma_ge {s : ℂ} (hs : 1 ≤ s.re) :
    Real.Gamma s.re * Real.exp (-(Real.pi / 2) * |s.im|) ≤ ‖Complex.Gamma s‖ := by
  have hdecomp : s = (s.re : ℂ) + s.im * I := (Complex.re_add_im s).symm
  have ht := exp_le_norm_Gamma_one_add_mul_I s.im
  rcases eq_or_lt_of_le hs with h1 | h1
  · have : (1 : ℂ) + s.im * I = s := by
      conv_rhs => rw [hdecomp]
      rw [← h1]; simp
    rw [← h1, Real.Gamma_one, one_mul]
    rwa [this] at ht
  · have ha : 0 < s.re - 1 := sub_pos.2 h1
    have hu : 0 < ((s.re - 1 : ℝ) : ℂ).re := by simpa using h1
    have hv : 0 < ((1 : ℂ) + s.im * I).re := by simp
    have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
    have hsum : ((s.re - 1 : ℝ) : ℂ) + (1 + s.im * I) = s := by
      conv_rhs => rw [hdecomp]
      push_cast; ring
    rw [hsum, Complex.Gamma_ofReal] at hB
    have hn := congrArg norm hB
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos ha)] at hn
    have hbeta := norm_betaIntegral_le ha s.im
    have hG : Real.Gamma s.re = (s.re - 1) * Real.Gamma (s.re - 1) := by
      rw [← Real.Gamma_add_one ha.ne']; simp
    have hGpos := Real.Gamma_pos_of_pos ha
    have hnn : 0 ≤ ‖Complex.Gamma s‖ := norm_nonneg _
    -- Γ(x-1) |Γ(1+it)| = |Γ(s)| |B| ≤ |Γ(s)| / (x-1)
    have h2 : Real.Gamma (s.re - 1) * ‖Complex.Gamma (1 + s.im * I)‖ ≤
        ‖Complex.Gamma s‖ * (1 / (s.re - 1)) := by
      rw [hn]; exact mul_le_mul_of_nonneg_left hbeta hnn
    have h3 : Real.Gamma s.re * ‖Complex.Gamma (1 + s.im * I)‖ ≤ ‖Complex.Gamma s‖ := by
      rw [hG]
      have := mul_le_mul_of_nonneg_left h2 ha.le
      rw [mul_one_div, mul_div_cancel₀ _ ha.ne'] at this
      linarith [this]
    refine le_trans ?_ h3
    exact mul_le_mul_of_nonneg_left ht (Real.Gamma_pos_of_pos (by linarith)).le

/-- Γ(x) ≥ 1/2 for real x ≥ 1. -/
lemma half_le_Gamma {x : ℝ} (hx : 1 ≤ x) : 1 / 2 ≤ Real.Gamma x := by
  have mono : ∀ y : ℝ, 2 ≤ y → 1 ≤ Real.Gamma y := fun y hy => by
    have := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
    rwa [Real.Gamma_two] at this
  rcases le_total 2 x with h | h
  · linarith [mono x h]
  · have h1 := mono (x + 1) (by linarith)
    rw [Real.Gamma_add_one (by linarith)] at h1
    have hpos := Real.Gamma_pos_of_pos (by linarith : 0 < x)
    nlinarith

lemma exp_bound_aux {a b c σ τ n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hσ : σ ≤ n) (hτ : τ ≤ n) (hn : 0 ≤ n) :
    Real.exp (-((a + b + c) * (1 + n))) ≤
      Real.exp (-(a * σ)) * (Real.exp (-b) * Real.exp (-(c * τ))) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hσ ha, mul_le_mul_of_nonneg_left hτ hc, mul_nonneg hb hn]

lemma log_pi_nonneg : 0 ≤ Real.log Real.pi :=
  Real.log_nonneg (by linarith [Real.pi_gt_three])

/-- Explicit lower bound for |Γ_ℝ(s)| on Re s ≥ 2. -/
lemma norm_Gammaℝ_ge {s : ℂ} (hs : 2 ≤ s.re) :
    Real.exp (-((Real.log Real.pi + Real.log 2 + Real.pi) * (1 + ‖s‖))) ≤ ‖Complex.Gammaℝ s‖ := by
  have hre : (s / 2).re = s.re / 2 := by simp
  have him : (s / 2).im = s.im / 2 := by simp
  have hG := norm_Gamma_ge (s := s / 2) (by rw [hre]; linarith)
  rw [hre, him] at hG
  have hhalf := half_le_Gamma (x := s.re / 2) (by linarith)
  have hnorm : ‖Complex.Gammaℝ s‖ = Real.pi ^ (-(s.re / 2)) * ‖Complex.Gamma (s / 2)‖ := by
    rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 2
    rw [neg_div, Complex.neg_re, hre]
  have hpow : Real.pi ^ (-(s.re / 2)) = Real.exp (-(Real.log Real.pi * (s.re / 2))) := by
    rw [Real.rpow_def_of_pos Real.pi_pos]; congr 1; ring
  have hexp2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  have hE : Real.exp (-(Real.pi / 2) * |s.im / 2|) = Real.exp (-(Real.pi * (|s.im| / 4))) := by
    congr 1
    rw [abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]; ring
  have haux := exp_bound_aux (a := Real.log Real.pi) (b := Real.log 2) (c := Real.pi)
    (σ := s.re / 2) (τ := |s.im| / 4) (n := ‖s‖) log_pi_nonneg (Real.log_nonneg one_le_two)
    Real.pi_pos.le (by linarith [Complex.re_le_norm s, norm_nonneg s])
    (by linarith [Complex.abs_im_le_norm s, norm_nonneg s]) (norm_nonneg s)
  rw [hnorm, hpow]
  refine haux.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [hexp2, ← hE]
  refine le_trans ?_ hG
  exact mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le

/-- Explicit lower bound for |Γ_ℂ(s)| on Re s ≥ 1. -/
lemma norm_Gammaℂ_ge {s : ℂ} (hs : 1 ≤ s.re) :
    Real.exp (-((Real.log (2 * Real.pi) + 0 + Real.pi) * (1 + ‖s‖))) ≤ ‖Complex.Gammaℂ s‖ := by
  have hG := norm_Gamma_ge hs
  have hhalf := half_le_Gamma hs
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm : ‖Complex.Gammaℂ s‖ = 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖ := by
    have hc : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.Gammaℂ_def, norm_mul, norm_mul, hc, Complex.norm_cpow_eq_rpow_re_of_pos h2pi]
    simp
  have hpow : (2 * Real.pi) ^ (-s.re) = Real.exp (-(Real.log (2 * Real.pi) * s.re)) := by
    rw [Real.rpow_def_of_pos h2pi]; congr 1; ring
  have hE : Real.exp (-(Real.pi / 2) * |s.im|) = Real.exp (-(Real.pi * (|s.im| / 2))) := by
    congr 1; ring
  have haux := exp_bound_aux (a := Real.log (2 * Real.pi)) (b := 0) (c := Real.pi)
    (σ := s.re) (τ := |s.im| / 2) (n := ‖s‖)
    (Real.log_nonneg (by linarith [Real.pi_gt_three])) le_rfl
    Real.pi_pos.le (Complex.re_le_norm s)
    (by linarith [Complex.abs_im_le_norm s, norm_nonneg s]) (norm_nonneg s)
  rw [hnorm, hpow]
  refine haux.trans ?_
  rw [neg_zero, Real.exp_zero, one_mul, ← hE]
  have hE0 : 0 ≤ Real.exp (-(Real.pi / 2) * |s.im|) := (Real.exp_pos _).le
  have hP0 : 0 ≤ Real.exp (-(Real.log (2 * Real.pi) * s.re)) := (Real.exp_pos _).le
  have h3 : Real.exp (-(Real.pi / 2) * |s.im|) ≤ 2 * ‖Complex.Gamma s‖ := by
    have := mul_le_mul_of_nonneg_right hhalf hE0
    linarith
  calc Real.exp (-(Real.log (2 * Real.pi) * s.re)) * Real.exp (-(Real.pi / 2) * |s.im|)
      ≤ Real.exp (-(Real.log (2 * Real.pi) * s.re)) * (2 * ‖Complex.Gamma s‖) :=
        mul_le_mul_of_nonneg_left h3 hP0
    _ = 2 * Real.exp (-(Real.log (2 * Real.pi) * s.re)) * ‖Complex.Gamma s‖ := by ring

theorem exists_Gamma_factor_lower (r1 r2 : ℕ) : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re →
    Real.exp (-(C * (1 + ‖s‖))) ≤ ‖Complex.Gammaℝ s ^ r1 * Complex.Gammaℂ s ^ r2‖ := by
  refine ⟨r1 * (Real.log Real.pi + Real.log 2 + Real.pi) +
    r2 * (Real.log (2 * Real.pi) + 0 + Real.pi), fun s hs => ?_⟩
  have hR := norm_Gammaℝ_ge hs
  have hC := norm_Gammaℂ_ge (s := s) (by linarith)
  rw [norm_mul, norm_pow, norm_pow]
  have e : Real.exp (-((r1 * (Real.log Real.pi + Real.log 2 + Real.pi) +
      r2 * (Real.log (2 * Real.pi) + 0 + Real.pi)) * (1 + ‖s‖))) =
      Real.exp (-((Real.log Real.pi + Real.log 2 + Real.pi) * (1 + ‖s‖))) ^ r1 *
      Real.exp (-((Real.log (2 * Real.pi) + 0 + Real.pi) * (1 + ‖s‖))) ^ r2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [e]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hR r1)
    (pow_le_pow_left₀ (Real.exp_pos _).le hC r2) (pow_nonneg (Real.exp_pos _).le _)
    (pow_nonneg (norm_nonneg _) _)

end CMClassNumber.GammaLowerA

