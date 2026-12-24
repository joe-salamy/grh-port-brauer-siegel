module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.PLA.Growth

@[expose] public section

/-!
# PLA (3): Phragmén–Lindelöf application
-/

open Complex Filter Asymptotics Bornology Set
open scoped Topology

namespace CMClassNumber.PLA

/-- Phragmén–Lindelöf step: growth of order `< 2` of `E (s - a) / E s` on the half-plane, plus
boundedness on the real axis, plus modulus one on the boundary line, give `‖E (s - a)‖ ≤ ‖E s‖`. -/
theorem norm_shift_le_of_growth {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hFE : ∀ s, E (1 - s) = E s)
    (hconj : ∀ s, E ((starRingEnd ℂ) s) = (starRingEnd ℂ) (E s))
    (hne : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0)
    {a : ℝ} (ha : 0 < a)
    (hgrowth : ∃ B c T : ℝ, 0 ≤ B ∧ 0 ≤ c ∧ c < 2 ∧ ∀ s : ℂ, 1 / 2 + a / 2 ≤ s.re → T ≤ ‖s‖ →
      ‖E (s - a)‖ ≤ Real.exp (B * ‖s‖ ^ c) * ‖E s‖)
    (hbdd : ∃ M X : ℝ, ∀ x : ℝ, X ≤ x → ‖E ((x - a : ℝ) : ℂ)‖ ≤ M * ‖E (x : ℂ)‖) :
    ∀ s : ℂ, 1 / 2 + a / 2 ≤ s.re → ‖E (s - a)‖ ≤ ‖E s‖ := by
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = ((1 / 2 + a / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hqre : q.re = 1 / 2 + a / 2 := by rw [hq, Complex.ofReal_re]
  have hqn : ‖q‖ = 1 / 2 + a / 2 := by
    rw [hq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun z => E (z + q - a) / E (z + q) := ⟨_, rfl⟩
  have hfz : ∀ z, f z = E (z + q - a) / E (z + q) := fun z => by rw [hf]
  have hne' : ∀ z : ℂ, 0 ≤ z.re → E (z + q) ≠ 0 := by
    intro z hz
    apply hne
    rw [Complex.add_re, hqre]
    linarith
  have hd : DiffContOnCl ℂ f {z | 0 < z.re} := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOfPred_lt_re]
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have h1 : DifferentiableAt ℂ (fun z : ℂ => E (z + q - a)) z :=
      (hE (z + q - a)).comp z (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => E (z + q)) z :=
      (hE (z + q)).comp z (by fun_prop)
    rw [hf]
    exact h1.div h2 (hne' z hz)
  have hexp : ∃ c < (2 : ℝ), ∃ B,
      f =O[cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}] fun z => Real.exp (B * ‖z‖ ^ c) := by
    obtain ⟨B, c, T, hB, hc0, hc2, hg⟩ := hgrowth
    refine ⟨c, hc2, B * 2 ^ c, IsBigO.of_bound 1 ?_⟩
    rw [eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop
      (max (T + (1 / 2 + a / 2)) (1 / 2 + a / 2))] with z hz hzre
    have hz1 : T + (1 / 2 + a / 2) ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hz2 : 1 / 2 + a / 2 ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hzre' : 0 < z.re := hzre
    have h1 : T ≤ ‖z + q‖ := by
      have h := norm_sub_le (z + q) q
      rw [add_sub_cancel_right] at h
      linarith
    have h2 : ‖z + q‖ ≤ 2 * ‖z‖ := by
      have h := norm_add_le z q
      linarith
    have h3 := hg (z + q) (by rw [Complex.add_re, hqre]; linarith) h1
    have h4 : 0 < ‖E (z + q)‖ := norm_pos_iff.mpr (hne' z hzre'.le)
    have h5 : ‖f z‖ ≤ Real.exp (B * ‖z + q‖ ^ c) := by
      rw [hfz, norm_div, div_le_iff₀ h4]
      exact h3
    have h6 : B * ‖z + q‖ ^ c ≤ B * 2 ^ c * ‖z‖ ^ c := by
      rw [mul_assoc, ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h2 hc0) hB
    simp only [one_mul, Real.norm_eq_abs, Real.abs_exp]
    exact h5.trans (Real.exp_le_exp.mpr h6)
  have hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f x‖ := by
    obtain ⟨M, X, hM⟩ := hbdd
    apply isBoundedUnder_of_eventually_le (a := M)
    filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have h0 : E ((x : ℂ) + q) ≠ 0 := hne' x (by simpa using hx0)
    have h4 : 0 < ‖E ((x : ℂ) + q)‖ := norm_pos_iff.mpr h0
    have h1 := hM (x + (1 / 2 + a / 2)) (by linarith)
    have e1 : (((x + (1 / 2 + a / 2) - a : ℝ)) : ℂ) = (x : ℂ) + q - a := by
      rw [hq]; push_cast; ring
    have e2 : (((x + (1 / 2 + a / 2) : ℝ)) : ℂ) = (x : ℂ) + q := by
      rw [hq]; push_cast; ring
    rw [e1, e2] at h1
    rw [hfz, norm_div, div_le_iff₀ h4]
    exact h1
  have him : ∀ x : ℝ, ‖f (x * I)‖ ≤ 1 := by
    intro x
    have e : (x : ℂ) * I + q - a = 1 - (starRingEnd ℂ) ((x : ℂ) * I + q) := by
      rw [hq]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have h0 := hne' ((x : ℂ) * I) (by simp)
    rw [hfz, e, hFE, hconj, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr h0)]
  intro s hs
  have hz : 0 ≤ (s - q).re := by
    rw [Complex.sub_re, hqre]
    linarith
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real hd hexp hre him hz
  have h0 := hne' (s - q) hz
  rw [hfz, sub_add_cancel] at key
  rw [sub_add_cancel] at h0
  rwa [norm_div, div_le_one (norm_pos_iff.mpr h0)] at key

end CMClassNumber.PLA
