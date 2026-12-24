module

/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
public import ClaimProof.BrauerSiegel.Defs

@[expose] public section

/-!
# The limits σ → 1⁺ of the σ-dependent terms

* the local factor `lf q σ = -log(1 - q^{-σ})`: value at `1`, monotonicity, bound by
  `log q / (√q - 1)`, and dominated convergence for `∑ φ_q lf q σ`;
* the archimedean terms `lgR`, `lgC` at `1`;
* the Harnack weight `lam σ → 0` and `lam σ · ψ(σ) → 0`.
-/

noncomputable section
open NumberField Filter Topology

namespace BrauerSiegel

/-! ### The local factor -/

theorem lf_zero_left {σ : ℝ} (hσ : σ ≠ 0) : lf 0 σ = 0 := by
  simp [lf, Real.zero_rpow (neg_ne_zero.mpr hσ)]

theorem lf_one_left (σ : ℝ) : lf 1 σ = 0 := by
  simp [lf]

private lemma two_le_cast {q : ℕ} (hq : 2 ≤ q) : (2 : ℝ) ≤ q := by exact_mod_cast hq

theorem rpow_neg_lt_one {q : ℕ} (hq : 2 ≤ q) {σ : ℝ} (hσ : 0 < σ) : (q : ℝ) ^ (-σ) < 1 := by
  have h1 : (1 : ℝ) < q := by have := two_le_cast hq; linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)

theorem lf_one (q : ℕ) : lf q 1 = Real.log ((q : ℝ) / ((q : ℝ) - 1)) := by
  rcases Nat.lt_or_ge q 2 with h | h
  · interval_cases q
    · simp [lf]
    · simp [lf]
  · have hq : (2 : ℝ) ≤ q := two_le_cast h
    have h0 : (q : ℝ) ≠ 0 := by linarith
    have e : 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / q := by field_simp
    unfold lf
    rw [Real.rpow_neg_one, ← Real.log_inv, e, inv_div]

theorem lf_le_lf_one (q : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) : lf q σ ≤ lf q 1 := by
  rcases Nat.lt_or_ge q 2 with h | h
  · interval_cases q
    · rw [lf_zero_left (by linarith), lf_zero_left one_ne_zero]
    · rw [lf_one_left, lf_one_left]
  · have hq : (1 : ℝ) < q := by have := two_le_cast h; linarith
    unfold lf
    have h1 : (q : ℝ) ^ (-σ) ≤ (q : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    have h2 : (q : ℝ) ^ (-(1 : ℝ)) < 1 := rpow_neg_lt_one h one_pos
    have := Real.log_le_log (by linarith : 0 < 1 - (q : ℝ) ^ (-(1 : ℝ)))
      (by linarith : 1 - (q : ℝ) ^ (-(1 : ℝ)) ≤ 1 - (q : ℝ) ^ (-σ))
    linarith

theorem lf_nonneg' (q : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 ≤ lf q σ := by
  rcases Nat.lt_or_ge q 2 with h | h
  · interval_cases q
    · rw [lf_zero_left hσ.ne']
    · rw [lf_one_left]
  · unfold lf
    have h2 := rpow_neg_lt_one h hσ
    have h3 : 0 < (q : ℝ) ^ (-σ) :=
      Real.rpow_pos_of_pos (by have := two_le_cast h; linarith) _
    have := Real.log_nonpos (by linarith : 0 ≤ 1 - (q : ℝ) ^ (-σ)) (by linarith)
    linarith

theorem lf_one_le (q : ℕ) : lf q 1 ≤ Real.log q / (Real.sqrt q - 1) := by
  rcases Nat.lt_or_ge q 2 with h | h
  · interval_cases q
    · simp [lf]
    · simp [lf]
  · have hq : (2 : ℝ) ≤ q := two_le_cast h
    rw [lf_one]
    have hs : 1 < Real.sqrt q := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (by linarith)
    have hlog : 1 / 2 < Real.log q := by
      have h2 := Real.log_two_gt_d9
      have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq
      linarith
    have h1 : Real.log ((q : ℝ) / ((q : ℝ) - 1)) ≤ 1 / ((q : ℝ) - 1) := by
      have hpos : 0 < (q : ℝ) / ((q : ℝ) - 1) := by apply div_pos <;> linarith
      have h4 := Real.log_le_sub_one_of_pos hpos
      have hne : (q : ℝ) - 1 ≠ 0 := by linarith
      have e : (q : ℝ) / ((q : ℝ) - 1) - 1 = 1 / ((q : ℝ) - 1) := by
        field_simp
        ring
      linarith
    have h2 : 1 / ((q : ℝ) - 1) ≤ Real.log q / (Real.sqrt q - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog.le) (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1),
        mul_self_nonneg (Real.sqrt q - 1)]
    linarith

theorem continuousAt_lf (q : ℕ) {σ : ℝ} (hσ : 0 < σ) : ContinuousAt (lf q) σ := by
  rcases Nat.lt_or_ge q 2 with h | h
  · interval_cases q
    · have : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 σ] lf 0 := by
        filter_upwards [isOpen_ne.mem_nhds hσ.ne'] with s hs
        exact (lf_zero_left hs).symm
      exact continuousAt_const.congr this
    · have : lf 1 = fun _ => 0 := funext lf_one_left
      rw [this]
      exact continuousAt_const
  · have hq0 : (q : ℝ) ≠ 0 := by have := two_le_cast h; linarith
    have h1 : ContinuousAt (fun s : ℝ => (q : ℝ) ^ (-s)) σ :=
      (Real.continuousAt_const_rpow hq0).comp continuousAt_neg
    have h2 : ContinuousAt (fun s : ℝ => 1 - (q : ℝ) ^ (-s)) σ := continuousAt_const.sub h1
    exact (h2.log (by have := rpow_neg_lt_one h hσ; linarith)).neg

theorem tendsto_tsum_lf {φ : ℕ → ℝ} (hφ : ∀ q, 0 ≤ φ q)
    (hsum : Summable (fun q : ℕ => φ q * lf q 1)) :
    Tendsto (fun σ : ℝ => ∑' q : ℕ, φ q * lf q σ) (𝓝[>] 1) (𝓝 (∑' q : ℕ, φ q * lf q 1)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun q => φ q * lf q 1) hsum ?_ ?_
  · intro q
    exact ((continuousAt_lf q one_pos).tendsto.mono_left nhdsWithin_le_nhds).const_mul (φ q)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ q
    have hσ1 : (1 : ℝ) ≤ σ := (Set.mem_Ioi.mp hσ).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ q) (lf_nonneg' q (by linarith)))]
    exact mul_le_mul_of_nonneg_left (lf_le_lf_one q hσ1) (hφ q)

theorem summable_phi_lf_one {φ : ℕ → ℝ} (hφ : ∀ q, 0 ≤ φ q)
    (hs : Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1))) :
    Summable (fun q : ℕ => φ q * lf q 1) := by
  refine Summable.of_nonneg_of_le (fun q => mul_nonneg (hφ q) (lf_nonneg' q one_pos))
    (fun q => ?_) hs
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (lf_one_le q) (hφ q)

/-! ### The archimedean terms -/

theorem lgR_one : CMClassNumber.lgR 1 = 0 := by
  rw [CMClassNumber.lgR, CMClassNumber.log_Gamma_one_half]
  ring

theorem lgC_one : CMClassNumber.lgC 1 = -Real.log Real.pi := by
  rw [CMClassNumber.lgC, Real.Gamma_one, Real.log_one,
    Real.log_mul (by norm_num) Real.pi_ne_zero]
  ring

theorem tendsto_lgR : Tendsto CMClassNumber.lgR (𝓝[>] 1) (𝓝 0) := by
  have h := (CMClassNumber.hasDerivAt_lgR one_pos).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  rwa [lgR_one] at h

theorem tendsto_lgC : Tendsto CMClassNumber.lgC (𝓝[>] 1) (𝓝 (-Real.log Real.pi)) := by
  have h := (CMClassNumber.hasDerivAt_lgC one_pos).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  rwa [lgC_one] at h

/-! ### The Harnack weight -/

theorem lam_nonneg {σ : ℝ} (hσ : 1 ≤ σ) : 0 ≤ lam σ := by
  unfold lam
  exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))

theorem lam_one : lam 1 = 0 := by
  norm_num [lam]

theorem continuousAt_lam_one : ContinuousAt lam 1 := by
  have h0 : ContinuousAt (fun σ : ℝ => σ - 1 / 2) 1 := by fun_prop
  have h1 : ContinuousAt (fun σ : ℝ => 2 * σ - 1) 1 := by fun_prop
  exact h0.mul (h1.log (by norm_num))

theorem tendsto_lam : Tendsto lam (𝓝[>] 1) (𝓝 0) := by
  have h := continuousAt_lam_one.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  rwa [lam_one] at h

/-- `lam σ · f σ → 0` as `σ → 1⁺` for any `f` bounded on `(1, 2)`. -/
theorem tendsto_lam_mul_of_bounded {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ σ : ℝ, 1 < σ → σ < 2 → |f σ| ≤ C) :
    Tendsto (fun σ => lam σ * f σ) (𝓝[>] 1) (𝓝 0) := by
  have hC : Tendsto (fun σ => lam σ * C) (𝓝[>] 1) (𝓝 0) := by
    simpa using tendsto_lam.mul_const C
  refine squeeze_zero_norm' ?_ hC
  have h2 : ∀ᶠ σ : ℝ in 𝓝[>] 1, σ < 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h2] with σ hσ hσ2
  have hσ1 : 1 < σ := hσ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lam_nonneg hσ1.le)]
  exact mul_le_mul_of_nonneg_left (hf σ hσ1 hσ2) (lam_nonneg hσ1.le)

/-- The digamma function is bounded on compact subintervals of `(0, ∞)` (by monotonicity). -/
theorem abs_dg_le {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    |CMClassNumber.dg x| ≤ |CMClassNumber.dg a| + |CMClassNumber.dg b| := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have h1 := CMClassNumber.dg_monotoneOn (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hx) hax
  have h2 := CMClassNumber.dg_monotoneOn (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (lt_of_lt_of_le hx hxb)) hxb
  have h3 := neg_abs_le (CMClassNumber.dg a)
  have h4 := abs_nonneg (CMClassNumber.dg b)
  have h5 := le_abs_self (CMClassNumber.dg b)
  have h6 := abs_nonneg (CMClassNumber.dg a)
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_lam_mul_psiR :
    Tendsto (fun σ => lam σ * CMClassNumber.psiR σ) (𝓝[>] 1) (𝓝 0) := by
  refine tendsto_lam_mul_of_bounded
    (C := |Real.log Real.pi| / 2 + (|CMClassNumber.dg (1 / 2)| + |CMClassNumber.dg 1|) / 2)
    fun σ h1 h2 => ?_
  have hd := abs_le.mp (abs_dg_le (a := 1 / 2) (b := 1) (x := σ / 2) (by norm_num)
    (by linarith) (by linarith))
  have h3 := neg_abs_le (Real.log Real.pi)
  have h4 := le_abs_self (Real.log Real.pi)
  unfold CMClassNumber.psiR
  rw [abs_le]
  constructor <;> linarith [hd.1, hd.2]

theorem tendsto_lam_mul_psiC :
    Tendsto (fun σ => lam σ * CMClassNumber.psiC σ) (𝓝[>] 1) (𝓝 0) := by
  refine tendsto_lam_mul_of_bounded
    (C := |Real.log (2 * Real.pi)| + (|CMClassNumber.dg 1| + |CMClassNumber.dg 2|))
    fun σ h1 h2 => ?_
  have hd := abs_le.mp (abs_dg_le (a := 1) (b := 2) (x := σ) one_pos h1.le h2.le)
  have h3 := neg_abs_le (Real.log (2 * Real.pi))
  have h4 := le_abs_self (Real.log (2 * Real.pi))
  unfold CMClassNumber.psiC
  rw [abs_le]
  constructor <;> linarith [hd.1, hd.2]

end BrauerSiegel
