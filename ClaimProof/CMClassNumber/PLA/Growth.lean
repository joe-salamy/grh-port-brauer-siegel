module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.PLA.Disc

@[expose] public section

/-!
# PLA (2): growth bound for `E (s - a) / E s` on `Re s ≥ 1/2 + a/2`
-/

open Complex Metric Set

namespace CMClassNumber.PLA

private lemma aux_pow {C c' c x : ℝ} (hx : 1 ≤ x) (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    C * (1 + x ^ c') ≤ 2 * |C| * x ^ c := by
  have h1 : x ^ c' ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le hx hc
  have h2 : 1 ≤ x ^ c := Real.one_le_rpow hx hc0
  have h3 : 0 ≤ x ^ c' := Real.rpow_nonneg (by linarith) _
  calc C * (1 + x ^ c') ≤ |C| * (1 + x ^ c') :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    _ ≤ |C| * (x ^ c + x ^ c) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = 2 * |C| * x ^ c := by ring

/-- Normalize the two growth hypotheses to a common shape, valid for `‖s‖ ≥ 1`. -/
theorem normalize_bounds {E : ℂ → ℂ}
    (hup : ∃ C c : ℝ, c < 2 ∧ ∀ s : ℂ, ‖E s‖ ≤ Real.exp (C * (1 + ‖s‖ ^ c)))
    (hlow : ∃ σ₀ C c : ℝ, c < 2 ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      Real.exp (-(C * (1 + ‖s‖ ^ c))) ≤ ‖E s‖) (m : ℝ) :
    ∃ σ₁ A c : ℝ, m ≤ σ₁ ∧ 0 < A ∧ 1 ≤ c ∧ c < 2 ∧
      (∀ s : ℂ, 1 ≤ ‖s‖ → ‖E s‖ ≤ Real.exp (A * ‖s‖ ^ c)) ∧
      (∀ s : ℂ, σ₁ ≤ s.re → Real.exp (-(A * ‖s‖ ^ c)) ≤ ‖E s‖) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := hup
  obtain ⟨σ₀, C₂, c₂, hc₂, h₂⟩ := hlow
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max 1 (max c₁ c₂) := ⟨_, rfl⟩
  have hc1 : (1 : ℝ) ≤ c := hc ▸ le_max_left _ _
  have hcc₁ : c₁ ≤ c := hc ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hcc₂ : c₂ ≤ c := hc ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hc2 : c < 2 := by
    rw [hc, max_lt_iff, max_lt_iff]
    exact ⟨by norm_num, hc₁, hc₂⟩
  refine ⟨max (max σ₀ m) 1, 2 * (|C₁| + |C₂|) + 1, c,
    (le_max_right _ _).trans (le_max_left _ _), by positivity, hc1, hc2, ?_, ?_⟩
  · intro s hs
    refine (h₁ s).trans (Real.exp_le_exp.mpr ?_)
    have hp : 0 ≤ ‖s‖ ^ c := Real.rpow_nonneg (norm_nonneg _) _
    have h3 := aux_pow (C := C₁) hs hcc₁ (by linarith)
    have h4 : 0 ≤ (2 * |C₂| + 1) * ‖s‖ ^ c := mul_nonneg (by positivity) hp
    nlinarith [h3, h4]
  · intro s hs
    have hs1 : 1 ≤ ‖s‖ :=
      ((le_max_right (max σ₀ m) 1).trans hs).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm s))
    have hs0 : σ₀ ≤ s.re := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
    refine le_trans (Real.exp_le_exp.mpr ?_) (h₂ s hs0)
    have hp : 0 ≤ ‖s‖ ^ c := Real.rpow_nonneg (norm_nonneg _) _
    have h3 := aux_pow (C := C₂) hs1 hcc₂ (by linarith)
    have h4 : 0 ≤ (2 * |C₁| + 1) * ‖s‖ ^ c := mul_nonneg (by positivity) hp
    nlinarith [h3, h4]

/-- Lower bound for `‖E s‖` on the whole half-plane `Re s ≥ 1/2 + a/2`, for `‖s‖` large:
far right it is the hypothesis, in the strip it is the disc lemma. -/
theorem lower_bound_halfplane {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hne : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0) {a σ₁ A c : ℝ} (ha : 0 < a)
    (hσ : 3 / 2 + a / 2 ≤ σ₁) (hA : 0 < A) (hc : 0 ≤ c)
    (h₁ : ∀ s : ℂ, 1 ≤ ‖s‖ → ‖E s‖ ≤ Real.exp (A * ‖s‖ ^ c))
    (h₂ : ∀ s : ℂ, σ₁ ≤ s.re → Real.exp (-(A * ‖s‖ ^ c)) ≤ ‖E s‖) :
    ∀ s : ℂ, 1 / 2 + a / 2 ≤ s.re → 2 * σ₁ + 3 ≤ ‖s‖ →
      Real.exp (-(A * (3 * ‖s‖) ^ c * (1 + 4 * (σ₁ + 1 / 2 - a / 2) / (a / 4)))) ≤ ‖E s‖ := by
  intro s hs hT
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = σ₁ + 1 / 2 - a / 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = σ₁ + 1 / 2 - a / 4 := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := by linarith
  have hrR : r < R := by linarith
  have hRr : R - r = a / 4 := by rw [hr, hR]; ring
  have hs0 : 0 < ‖s‖ := by linarith
  have hK : 1 ≤ 1 + 4 * r / (a / 4) := by
    have : 0 ≤ 4 * r / (a / 4) := by positivity
    linarith
  have hL : 0 < A * (3 * ‖s‖) ^ c := by positivity
  have hmono : ∀ w : ℂ, ‖w‖ ≤ 3 * ‖s‖ → A * ‖w‖ ^ c ≤ A * (3 * ‖s‖) ^ c := fun w hw =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hw hc) hA.le
  rcases le_or_gt σ₁ s.re with h | h
  · refine le_trans (Real.exp_le_exp.mpr ?_) (h₂ s h)
    have h1 := hmono s (by linarith)
    have h2 : A * (3 * ‖s‖) ^ c * 1 ≤ A * (3 * ‖s‖) ^ c * (1 + 4 * r / (a / 4)) :=
      mul_le_mul_of_nonneg_left hK hL.le
    linarith
  · obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, s₀ = ⟨σ₁ + 1, s.im⟩ := ⟨_, rfl⟩
    have hs₀re : s₀.re = σ₁ + 1 := by rw [hs₀]
    have hs₀im : s₀.im = s.im := by rw [hs₀]
    have hsub : ‖s - s₀‖ ≤ r := by
      have h1 : s - s₀ = ((s.re - (σ₁ + 1) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [hs₀re]
        · simp [hs₀im]
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hs₀n' : ‖s₀‖ ≤ ‖s‖ + r := by
      have h1 := norm_sub_le s (s - s₀)
      rw [sub_sub_cancel] at h1
      linarith
    have hs₀n : ‖s₀‖ ≤ 3 * ‖s‖ := by linarith
    have him : σ₁ + 3 ≤ |s.im| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      have h2 : |s.re| ≤ σ₁ := by
        rw [abs_of_nonneg (by linarith)]; exact h.le
      linarith
    have key := norm_lower_of_zeroFree_ball (E := E) (s₀ := s₀) (R := R) (r := r)
      (L := A * (3 * ‖s‖) ^ c) hE.differentiableOn ?_ hr0 hrR hL ?_ ?_ hsub
    · rw [hRr] at key
      exact key
    · intro w hw
      apply hne
      have hw' : ‖w - s₀‖ < R := by simpa [dist_eq_norm] using hw
      have h1 : |(w - s₀).re| < R := (Complex.abs_re_le_norm _).trans_lt hw'
      rw [Complex.sub_re, hs₀re, abs_lt] at h1
      linarith [h1.1]
    · intro w hw
      have hw' : ‖w - s₀‖ < R := by simpa [dist_eq_norm] using hw
      have h1 : |(w - s₀).im| < R := (Complex.abs_im_le_norm _).trans_lt hw'
      rw [Complex.sub_im, hs₀im] at h1
      have hw1 : 1 ≤ ‖w‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm w)
        have h3 := abs_sub_abs_le_abs_sub s.im w.im
        rw [abs_sub_comm] at h3
        linarith
      have hw3 : ‖w‖ ≤ 3 * ‖s‖ := by
        have h3 := norm_add_le s₀ (w - s₀)
        rw [add_sub_cancel] at h3
        linarith
      exact (h₁ w hw1).trans (Real.exp_le_exp.mpr (hmono w hw3))
    · have h1 : σ₁ ≤ s₀.re := by rw [hs₀re]; linarith
      refine le_trans (Real.exp_le_exp.mpr ?_) (h₂ s₀ h1)
      have h2 := hmono s₀ hs₀n
      linarith

/-- Growth bound of order `< 2` for the quotient `E (s - a) / E s`. -/
theorem growth_of_xiLike {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hne : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0)
    (hup : ∃ C c : ℝ, c < 2 ∧ ∀ s : ℂ, ‖E s‖ ≤ Real.exp (C * (1 + ‖s‖ ^ c)))
    (hlow : ∃ σ₀ C c : ℝ, c < 2 ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      Real.exp (-(C * (1 + ‖s‖ ^ c))) ≤ ‖E s‖) {a : ℝ} (ha : 0 < a) :
    ∃ B c T : ℝ, 0 ≤ B ∧ 0 ≤ c ∧ c < 2 ∧ ∀ s : ℂ, 1 / 2 + a / 2 ≤ s.re → T ≤ ‖s‖ →
      ‖E (s - a)‖ ≤ Real.exp (B * ‖s‖ ^ c) * ‖E s‖ := by
  obtain ⟨σ₁, A, c, hm, hA, hc1, hc2, h₁, h₂⟩ := normalize_bounds hup hlow (3 / 2 + a / 2)
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 4 * (σ₁ + 1 / 2 - a / 2) / (a / 4) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have : 0 ≤ 4 * (σ₁ + 1 / 2 - a / 2) / (a / 4) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨A * 3 ^ c * (1 + K), c, max (2 * σ₁ + 3) (a + 1), by positivity, hc0, hc2, ?_⟩
  intro s hs hT
  have hT1 : 2 * σ₁ + 3 ≤ ‖s‖ := (le_max_left _ _).trans hT
  have hT2 : a + 1 ≤ ‖s‖ := (le_max_right _ _).trans hT
  have hlowE := lower_bound_halfplane hE hne ha hm hA hc0 h₁ h₂ s hs hT1
  rw [← hK] at hlowE
  have hpow : (3 * ‖s‖) ^ c = 3 ^ c * ‖s‖ ^ c := Real.mul_rpow (by norm_num) (norm_nonneg _)
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hsa1 : 1 ≤ ‖s - a‖ := by
    have h3 := norm_sub_norm_le s (a : ℂ)
    rw [hna] at h3
    linarith
  have hsa2 : ‖s - a‖ ≤ 3 * ‖s‖ := by
    have h3 := norm_sub_le s (a : ℂ)
    rw [hna] at h3
    linarith
  have hupE : ‖E (s - a)‖ ≤ Real.exp (A * (3 * ‖s‖) ^ c) :=
    (h₁ _ hsa1).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hsa2 hc0) hA.le))
  calc ‖E (s - a)‖ ≤ Real.exp (A * (3 * ‖s‖) ^ c) := hupE
    _ = Real.exp (A * 3 ^ c * (1 + K) * ‖s‖ ^ c) * Real.exp (-(A * (3 * ‖s‖) ^ c * K)) := by
        rw [← Real.exp_add, hpow]; congr 1; ring
    _ ≤ Real.exp (A * 3 ^ c * (1 + K) * ‖s‖ ^ c) * ‖E s‖ :=
        mul_le_mul_of_nonneg_left hlowE (Real.exp_pos _).le

end CMClassNumber.PLA
