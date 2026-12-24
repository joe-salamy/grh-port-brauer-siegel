module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.DigammaTools.Basic

@[expose] public section

/-!
# Digamma toolkit: sharp bounds

Sharp two-sided bounds `log x - 1/(2x) - 1/(12x²) ≤ ψ(x) ≤ log x - 1/(2x)`, a fourth-order upper
bound, their shifted forms, and Padé bounds for `log (1 + u)`.
-/

noncomputable section
open Set Filter Topology

namespace CMClassNumber

/-! ## Elementary logarithm inequalities (trapezoid rule with Euler–Maclaurin correction) -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ u, 0 ≤ u → HasDerivAt f (f' u) u) (hf' : ∀ u, 0 ≤ u → 0 ≤ f' u) {u : ℝ}
    (hu : 0 ≤ u) : 0 ≤ f u := by
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hd u (interior_subset hu)).deriv]
      exact hf' u (interior_subset hu)
  have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  rwa [h0] at this

private lemma hasDerivAt_auxA {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => t / 2 + 1 / 2 - (1 + t)⁻¹ / 2 - Real.log (1 + t))
      ((1 - (1 + u)⁻¹) ^ 2 / 2) u := by
  have hu1 : 1 + u ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have h := ((((hasDerivAt_id u).div_const 2).add_const (1 / 2)).sub
    ((h1.inv hu1).div_const 2)).sub (h1.log hu1)
  refine h.congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_auxB {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t) - t / 2 - 1 / 2 + (1 + t)⁻¹ / 2 + t ^ 2 / 12
        - (1 - (1 + t)⁻¹) ^ 2 / 12)
      (u ^ 4 / (6 * (1 + u) ^ 3)) u := by
  have hu1 : 1 + u ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have h := (((((h1.log hu1).sub ((hasDerivAt_id u).div_const 2)).sub_const (1 / 2)).add
    ((h1.inv hu1).div_const 2)).add (((hasDerivAt_id u).pow 2).div_const 12)).sub
    ((((h1.inv hu1).const_sub 1).pow 2).div_const 12)
  refine h.congr_deriv ?_
  simp only [id, Pi.inv_apply]
  norm_num
  field_simp
  ring

/-- Trapezoid bound: `log (x+1) - log x ≤ 1/(2x) + 1/(2(x+1))`. -/
theorem log_succ_sub_log_le {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / (2 * x) + 1 / (2 * (x + 1)) := by
  have hu : (0 : ℝ) ≤ 1 / x := by positivity
  have h := nonneg_of_deriv_nonneg (f := fun t : ℝ => t / 2 + 1 / 2 - (1 + t)⁻¹ / 2 - Real.log (1 + t))
    (by simp) (fun u hu => hasDerivAt_auxA hu) (fun u _ => by positivity) hu
  have e1 : (1 : ℝ) + 1 / x = (x + 1) / x := by field_simp
  have hlog : Real.log (1 + 1 / x) = Real.log (x + 1) - Real.log x := by
    rw [e1, Real.log_div (by positivity) hx.ne']
  have e2 : (1 / x / 2 + 1 / 2 - (1 + 1 / x)⁻¹ / 2 : ℝ) = 1 / (2 * x) + 1 / (2 * (x + 1)) := by
    rw [e1]; field_simp; ring
  rw [hlog, e2] at h
  linarith

/-- Corrected trapezoid bound:
`1/(2x) + 1/(2(x+1)) - 1/(12x²) + 1/(12(x+1)²) ≤ log (x+1) - log x`. -/
theorem le_log_succ_sub_log {x : ℝ} (hx : 0 < x) :
    1 / (2 * x) + 1 / (2 * (x + 1)) - 1 / (12 * x ^ 2) + 1 / (12 * (x + 1) ^ 2) ≤
      Real.log (x + 1) - Real.log x := by
  have hu : (0 : ℝ) ≤ 1 / x := by positivity
  have h := nonneg_of_deriv_nonneg (f := fun t : ℝ => Real.log (1 + t) - t / 2 - 1 / 2 +
      (1 + t)⁻¹ / 2 + t ^ 2 / 12 - (1 - (1 + t)⁻¹) ^ 2 / 12)
    (by simp) (fun u hu => hasDerivAt_auxB hu) (fun u _ => by positivity) hu
  have e1 : (1 : ℝ) + 1 / x = (x + 1) / x := by field_simp
  have hlog : Real.log (1 + 1 / x) = Real.log (x + 1) - Real.log x := by
    rw [e1, Real.log_div (by positivity) hx.ne']
  have e2 : (- (1 / x / 2) - 1 / 2 + (1 + 1 / x)⁻¹ / 2 + (1 / x) ^ 2 / 12
      - (1 - (1 + 1 / x)⁻¹) ^ 2 / 12 : ℝ) =
      -(1 / (2 * x) + 1 / (2 * (x + 1)) - 1 / (12 * x ^ 2) + 1 / (12 * (x + 1) ^ 2)) := by
    rw [e1]; field_simp; ring
  rw [hlog] at h
  linarith

/-! ## Sharp digamma bounds -/

private lemma nonneg_of_forall_nat {a x c : ℝ} (hx : 0 < x) (h : ∀ n : ℕ, -(c / (x + n)) ≤ a) :
    0 ≤ a := by
  by_contra hneg
  replace hneg := not_le.mp hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (-a))
  have hxn : 0 < x + (n : ℝ) := by positivity
  have h1 := h n
  have h2 : c / (x + n) < -a := by
    rw [div_lt_iff₀ hxn]
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith [mul_pos (neg_pos.mpr hneg) hx]
  linarith

/-- Sharp upper bound `ψ(x) ≤ log x - 1/(2x)`. -/
theorem dg_le_log_sub {x : ℝ} (hx : 0 < x) : dg x ≤ Real.log x - 1 / (2 * x) := by
  have step : ∀ y : ℝ, 0 < y →
      Real.log (y + 1) - 1 / (2 * (y + 1)) - dg (y + 1) ≤ Real.log y - 1 / (2 * y) - dg y := by
    intro y hy
    have h := log_succ_sub_log_le hy
    have e : 1 / y = 1 / (2 * y) + 1 / (2 * y) := by field_simp; ring
    rw [dg_add_one hy]
    linarith
  have key : ∀ n : ℕ, Real.log (x + n) - 1 / (2 * (x + n)) - dg (x + n) ≤
      Real.log x - 1 / (2 * x) - dg x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hxn : 0 < x + (n : ℝ) := by positivity
      have := step _ hxn
      rw [show x + ((n + 1 : ℕ) : ℝ) = (x + n) + 1 by push_cast; ring]
      linarith
  have : 0 ≤ Real.log x - 1 / (2 * x) - dg x := by
    refine nonneg_of_forall_nat (c := 1 / 2) hx (fun n => ?_)
    have hxn : 0 < x + (n : ℝ) := by positivity
    have h1 := dg_le_log hxn
    have e : 1 / (2 * (x + (n : ℝ))) = 1 / 2 / (x + n) := by field_simp
    have := key n
    rw [e] at this
    linarith
  linarith

/-- Sharp lower bound `log x - 1/(2x) - 1/(12x²) ≤ ψ(x)`. -/
theorem log_sub_le_dg {x : ℝ} (hx : 0 < x) :
    Real.log x - 1 / (2 * x) - 1 / (12 * x ^ 2) ≤ dg x := by
  have step : ∀ y : ℝ, 0 < y →
      dg (y + 1) - Real.log (y + 1) + 1 / (2 * (y + 1)) + 1 / (12 * (y + 1) ^ 2) ≤
        dg y - Real.log y + 1 / (2 * y) + 1 / (12 * y ^ 2) := by
    intro y hy
    have h := le_log_succ_sub_log hy
    have e : 1 / y = 1 / (2 * y) + 1 / (2 * y) := by field_simp; ring
    rw [dg_add_one hy]
    linarith
  have key : ∀ n : ℕ,
      dg (x + n) - Real.log (x + n) + 1 / (2 * (x + n)) + 1 / (12 * (x + n) ^ 2) ≤
        dg x - Real.log x + 1 / (2 * x) + 1 / (12 * x ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hxn : 0 < x + (n : ℝ) := by positivity
      have := step _ hxn
      rw [show x + ((n + 1 : ℕ) : ℝ) = (x + n) + 1 by push_cast; ring]
      linarith
  have : 0 ≤ dg x - Real.log x + 1 / (2 * x) + 1 / (12 * x ^ 2) := by
    refine nonneg_of_forall_nat (c := 1) hx (fun n => ?_)
    have hxn : 0 < x + (n : ℝ) := by positivity
    have h1 := log_sub_inv_le_dg hxn
    have h2 : (0 : ℝ) ≤ 1 / (2 * (x + n)) := by positivity
    have h3 : (0 : ℝ) ≤ 1 / (12 * (x + n) ^ 2) := by positivity
    have := key n
    linarith
  linarith

/-- Sharp lower bound for `dg x` after `n` shifts (gap to `dg_upper'` is `1/(12 (x+n)²)`). -/
theorem dg_lower' {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log (x + n) - 1 / (2 * (x + n)) - 1 / (12 * (x + n) ^ 2)
      - ∑ k ∈ Finset.range n, 1 / (x + k) ≤ dg x := by
  have hxn : 0 < x + (n : ℝ) := by positivity
  have h := log_sub_le_dg hxn
  rw [dg_add_nat hx n] at h
  linarith

/-- Sharp upper bound for `dg x` after `n` shifts. -/
theorem dg_upper' {x : ℝ} (hx : 0 < x) (n : ℕ) :
    dg x ≤ Real.log (x + n) - 1 / (2 * (x + n)) - ∑ k ∈ Finset.range n, 1 / (x + k) := by
  have hxn : 0 < x + (n : ℝ) := by positivity
  have h := dg_le_log_sub hxn
  rw [dg_add_nat hx n] at h
  linarith

/-! ## Fourth-order upper bound -/

private lemma hasDerivAt_auxC {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => t / 2 + 1 / 2 - (1 + t)⁻¹ / 2 - t ^ 2 / 12
        + (1 - (1 + t)⁻¹) ^ 2 / 12 + t ^ 4 / 120 - (1 - (1 + t)⁻¹) ^ 4 / 120 - Real.log (1 + t))
      (u ^ 6 * (u ^ 2 + 5 * u + 5) / (30 * (1 + u) ^ 5)) u := by
  have hu1 : 1 + u ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have a1 := ((hasDerivAt_id u).div_const 2).add_const (1 / 2)
  have a2 := a1.sub ((h1.inv hu1).div_const 2)
  have a3 := a2.sub (((hasDerivAt_id u).pow 2).div_const 12)
  have a4 := a3.add ((((h1.inv hu1).const_sub 1).pow 2).div_const 12)
  have a5 := a4.add (((hasDerivAt_id u).pow 4).div_const 120)
  have a6 := a5.sub ((((h1.inv hu1).const_sub 1).pow 4).div_const 120)
  have h := a6.sub (h1.log hu1)
  refine h.congr_deriv ?_
  simp only [id, Pi.inv_apply]
  norm_num
  field_simp
  ring

/-- Twice-corrected trapezoid bound. -/
theorem log_succ_sub_log_le' {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / (2 * x) + 1 / (2 * (x + 1)) - 1 / (12 * x ^ 2)
      + 1 / (12 * (x + 1) ^ 2) + 1 / (120 * x ^ 4) - 1 / (120 * (x + 1) ^ 4) := by
  have hu : (0 : ℝ) ≤ 1 / x := by positivity
  have h := nonneg_of_deriv_nonneg (f := fun t : ℝ => t / 2 + 1 / 2 - (1 + t)⁻¹ / 2 - t ^ 2 / 12
        + (1 - (1 + t)⁻¹) ^ 2 / 12 + t ^ 4 / 120 - (1 - (1 + t)⁻¹) ^ 4 / 120 - Real.log (1 + t))
    (by simp) (fun u hu => hasDerivAt_auxC hu) (fun u _ => by positivity) hu
  have e1 : (1 : ℝ) + 1 / x = (x + 1) / x := by field_simp
  have hlog : Real.log (1 + 1 / x) = Real.log (x + 1) - Real.log x := by
    rw [e1, Real.log_div (by positivity) hx.ne']
  have e2 : (1 / x / 2 + 1 / 2 - (1 + 1 / x)⁻¹ / 2 - (1 / x) ^ 2 / 12
      + (1 - (1 + 1 / x)⁻¹) ^ 2 / 12 + (1 / x) ^ 4 / 120 - (1 - (1 + 1 / x)⁻¹) ^ 4 / 120 : ℝ) =
      1 / (2 * x) + 1 / (2 * (x + 1)) - 1 / (12 * x ^ 2)
      + 1 / (12 * (x + 1) ^ 2) + 1 / (120 * x ^ 4) - 1 / (120 * (x + 1) ^ 4) := by
    rw [e1]; field_simp; ring
  rw [hlog, e2] at h
  linarith

private lemma nonneg_of_forall_nat' {a x c : ℝ} (hx : 0 < x)
    (h : ∀ n : ℕ, 1 ≤ n → -(c / (x + n)) ≤ a) : 0 ≤ a := by
  by_contra hneg
  replace hneg := not_le.mp hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (max (c / (-a)) 1)
  have hn1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hn2 : c / (-a) < n := (le_max_left _ _).trans_lt hn
  have hxn : 0 < x + (n : ℝ) := by positivity
  have h1 := h n (by exact_mod_cast hn1.le)
  have h2 : c / (x + n) < -a := by
    rw [div_lt_iff₀ hxn]
    rw [div_lt_iff₀ (by linarith)] at hn2
    nlinarith [mul_pos (neg_pos.mpr hneg) hx]
  linarith

/-- Fourth-order upper bound `ψ(x) ≤ log x - 1/(2x) - 1/(12x²) + 1/(120x⁴)`. -/
theorem dg_le_log_sub' {x : ℝ} (hx : 0 < x) :
    dg x ≤ Real.log x - 1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) := by
  have step : ∀ y : ℝ, 0 < y →
      Real.log (y + 1) - 1 / (2 * (y + 1)) - 1 / (12 * (y + 1) ^ 2) + 1 / (120 * (y + 1) ^ 4)
        - dg (y + 1) ≤
      Real.log y - 1 / (2 * y) - 1 / (12 * y ^ 2) + 1 / (120 * y ^ 4) - dg y := by
    intro y hy
    have h := log_succ_sub_log_le' hy
    have e : 1 / y = 1 / (2 * y) + 1 / (2 * y) := by field_simp; ring
    rw [dg_add_one hy]
    linarith
  have key : ∀ n : ℕ,
      Real.log (x + n) - 1 / (2 * (x + n)) - 1 / (12 * (x + n) ^ 2) + 1 / (120 * (x + n) ^ 4)
        - dg (x + n) ≤
      Real.log x - 1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) - dg x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hxn : 0 < x + (n : ℝ) := by positivity
      have := step _ hxn
      rw [show x + ((n + 1 : ℕ) : ℝ) = (x + n) + 1 by push_cast; ring]
      linarith
  have : 0 ≤ Real.log x - 1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) - dg x := by
    refine nonneg_of_forall_nat' (c := 1 / 12) hx (fun n hn => ?_)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hxn : 1 ≤ x + (n : ℝ) := by linarith
    have hpos : 0 < x + (n : ℝ) := by linarith
    have h1 := dg_le_log_sub hpos
    have h2 : 1 / (12 * (x + (n : ℝ)) ^ 2) ≤ 1 / (12 * (x + n)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have e : 1 / (12 * (x + (n : ℝ))) = 1 / 12 / (x + n) := by field_simp
    have h3 : (0 : ℝ) ≤ 1 / (120 * (x + n) ^ 4) := by positivity
    have := key n
    rw [e] at h2
    linarith
  linarith

/-- Fourth-order upper bound for `dg x` after `n` shifts
(gap to `dg_lower'` is `1/(120 (x+n)⁴)`). -/
theorem dg_upper'' {x : ℝ} (hx : 0 < x) (n : ℕ) :
    dg x ≤ Real.log (x + n) - 1 / (2 * (x + n)) - 1 / (12 * (x + n) ^ 2)
      + 1 / (120 * (x + n) ^ 4) - ∑ k ∈ Finset.range n, 1 / (x + k) := by
  have hxn : 0 < x + (n : ℝ) := by positivity
  have h := dg_le_log_sub' hxn
  rw [dg_add_nat hx n] at h
  linarith

/-! ## Padé bounds for `log (1 + u)`, `u ≥ 0` (errors `≤ u⁵/180` and `≤ u⁴/36`) -/

private lemma hasDerivAt_padeUpper {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => t * (6 + t) / (6 + 4 * t) - Real.log (1 + t))
      (u ^ 3 / ((3 + 2 * u) ^ 2 * (1 + u))) u := by
  have hu1 : 1 + u ≠ 0 := by positivity
  have hu2 : 6 + 4 * u ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have hn : HasDerivAt (fun t : ℝ => t * (6 + t)) (1 * (6 + u) + u * 1) u :=
    (hasDerivAt_id u).mul ((hasDerivAt_id u).const_add 6)
  have hd : HasDerivAt (fun t : ℝ => 6 + 4 * t) (4 * 1) u :=
    ((hasDerivAt_id u).const_mul 4).const_add 6
  have h := (hn.fun_div hd hu2).sub (h1.log hu1)
  refine h.congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_padeLower {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t) - 3 * t * (2 + t) / (6 + 6 * t + t ^ 2))
      (u ^ 4 / ((6 + 6 * u + u ^ 2) ^ 2 * (1 + u))) u := by
  have hu1 : 1 + u ≠ 0 := by positivity
  have hu2 : 6 + 6 * u + u ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have hn : HasDerivAt (fun t : ℝ => 3 * t * (2 + t)) (3 * 1 * (2 + u) + 3 * u * 1) u :=
    ((hasDerivAt_id u).const_mul 3).mul ((hasDerivAt_id u).const_add 2)
  have hd : HasDerivAt (fun t : ℝ => 6 + 6 * t + t ^ 2) (6 * 1 + 2 * u) u := by
    have := (((hasDerivAt_id u).const_mul 6).const_add 6).add ((hasDerivAt_id u).pow 2)
    refine this.congr_deriv ?_
    simp
  have h := (h1.log hu1).sub (hn.fun_div hd hu2)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Padé upper bound `log (1 + u) ≤ u (6 + u) / (6 + 4u)` for `u ≥ 0`. -/
theorem log_one_add_le_pade {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (6 + u) / (6 + 4 * u) := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t : ℝ => t * (6 + t) / (6 + 4 * t) - Real.log (1 + t))
    (by simp) (fun u hu => hasDerivAt_padeUpper hu) (fun u _ => by positivity) hu
  linarith

/-- Padé lower bound `3u (2 + u) / (6 + 6u + u²) ≤ log (1 + u)` for `u ≥ 0`. -/
theorem pade_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    3 * u * (2 + u) / (6 + 6 * u + u ^ 2) ≤ Real.log (1 + u) := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t : ℝ => Real.log (1 + t) - 3 * t * (2 + t) / (6 + 6 * t + t ^ 2))
    (by simp) (fun u hu => hasDerivAt_padeLower hu) (fun u _ => by positivity) hu
  linarith

/-- Padé upper bound in two-point form: for `0 < a ≤ b`,
`log b - log a ≤ (b - a)(5a + b) / (2a(a + 2b))` (error `≤ (b/a - 1)⁴/36`). -/
theorem log_sub_log_le_pade {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b - a) * (5 * a + b) / (2 * a * (a + 2 * b)) := by
  have hb : 0 < b := ha.trans_le hab
  have hu : 0 ≤ b / a - 1 := by rw [sub_nonneg, le_div_iff₀ ha]; linarith
  have h := log_one_add_le_pade hu
  rw [show 1 + (b / a - 1) = b / a by ring, Real.log_div hb.ne' ha.ne'] at h
  have e : (b / a - 1) * (6 + (b / a - 1)) / (6 + 4 * (b / a - 1)) =
      (b - a) * (5 * a + b) / (2 * a * (a + 2 * b)) := by
    have h1 : (6 + 4 * (b / a - 1)) ≠ 0 := ne_of_gt (by linarith)
    have h2 : 2 * a * (a + 2 * b) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2]
    field_simp
    ring
  rw [e] at h
  exact h

/-- Padé lower bound in two-point form: for `0 < a ≤ b`,
`3(b - a)(a + b) / (a² + 4ab + b²) ≤ log b - log a` (error `≤ (b/a - 1)⁵/180`). -/
theorem pade_le_log_sub_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    3 * (b - a) * (a + b) / (a ^ 2 + 4 * a * b + b ^ 2) ≤ Real.log b - Real.log a := by
  have hb : 0 < b := ha.trans_le hab
  have hu : 0 ≤ b / a - 1 := by rw [sub_nonneg, le_div_iff₀ ha]; linarith
  have h := pade_le_log_one_add hu
  rw [show 1 + (b / a - 1) = b / a by ring, Real.log_div hb.ne' ha.ne'] at h
  have e : 3 * (b / a - 1) * (2 + (b / a - 1)) / (6 + 6 * (b / a - 1) + (b / a - 1) ^ 2) =
      3 * (b - a) * (a + b) / (a ^ 2 + 4 * a * b + b ^ 2) := by
    have h1 : (6 + 6 * (b / a - 1) + (b / a - 1) ^ 2) ≠ 0 :=
      ne_of_gt (by have := sq_nonneg (b / a - 1); linarith)
    have h2 : a ^ 2 + 4 * a * b + b ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2]
    field_simp
    ring
  rw [e] at h
  exact h

end CMClassNumber
