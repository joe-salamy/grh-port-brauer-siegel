module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.DigammaTools.Stirling

@[expose] public section

/-!
# Digamma toolkit: certified numeric values

Logarithms of the primes `7, 11, 13, 29, 37`, and enclosures of `dg` and `log Γ` at the points
`101/100, 5/8, 21/40, 3/5, 9/16`. The proofs show how to use `dg_lower'`, `dg_upper''`,
`stirling_le_log_Gamma'`, `log_Gamma_le_stirling` and the Padé bounds in practice.
-/

noncomputable section
open Set Filter Topology

namespace CMClassNumber

/-- Mathlib's nine-digit bounds for `log 2, log 3, log 5`, as fractions. -/
theorem log_two_three_five_bounds :
    (6931471803 / 10000000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6931471808 / 10000000000 ∧
    (10986122885 / 10000000000 : ℝ) < Real.log 3 ∧ Real.log 3 < 10986122888 / 10000000000 ∧
    (16094379123 / 10000000000 : ℝ) < Real.log 5 ∧ Real.log 5 < 16094379126 / 10000000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Real.log_two_gt_d9; norm_num at this; linarith
  · have := Real.log_two_lt_d9; norm_num at this; linarith
  · have := Real.log_three_gt_d9; norm_num at this; linarith
  · have := Real.log_three_lt_d9; norm_num at this; linarith
  · have := Real.log_five_gt_d9; norm_num at this; linarith
  · have := Real.log_five_lt_d9; norm_num at this; linarith

/-! ## Logarithms of small primes -/

private lemma log_2400 : Real.log 2400 = 5 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
  rw [show (2400 : ℝ) = 2 ^ 5 * 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  norm_num

private lemma log_2401 : Real.log 2401 = 4 * Real.log 7 := by
  rw [show (2401 : ℝ) = 7 ^ 4 by norm_num, Real.log_pow]
  norm_num

theorem log_seven_gt : 1.94591014 < Real.log 7 := by
  have h := pade_le_log_sub_log (a := 2400) (b := 2401) (by norm_num) (by norm_num)
  rw [log_2401, log_2400] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

theorem log_seven_lt : Real.log 7 < 1.94591016 := by
  have h := log_sub_log_le_pade (a := 2400) (b := 2401) (by norm_num) (by norm_num)
  rw [log_2401, log_2400] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

private lemma log_120 : Real.log 120 = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (120 : ℝ) = 2 ^ 3 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

private lemma log_121 : Real.log 121 = 2 * Real.log 11 := by
  rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem log_eleven_gt : 2.39789526 < Real.log 11 := by
  have h := pade_le_log_sub_log (a := 120) (b := 121) (by norm_num) (by norm_num)
  rw [log_121, log_120] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

theorem log_eleven_lt : Real.log 11 < 2.39789528 := by
  have h := log_sub_log_le_pade (a := 120) (b := 121) (by norm_num) (by norm_num)
  rw [log_121, log_120] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

private lemma log_64 : Real.log 64 = 6 * Real.log 2 := by
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
  norm_num

private lemma log_65 : Real.log 65 = Real.log 5 + Real.log 13 := by
  rw [show (65 : ℝ) = 5 * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_thirteen_gt : 2.56494934 < Real.log 13 := by
  have h := pade_le_log_sub_log (a := 64) (b := 65) (by norm_num) (by norm_num)
  rw [log_65, log_64] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

theorem log_thirteen_lt : Real.log 13 < 2.56494937 := by
  have h := log_sub_log_le_pade (a := 64) (b := 65) (by norm_num) (by norm_num)
  rw [log_65, log_64] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

private lemma log_144 : Real.log 144 = 4 * Real.log 2 + 2 * Real.log 3 := by
  rw [show (144 : ℝ) = 2 ^ 4 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  norm_num

private lemma log_145 : Real.log 145 = Real.log 5 + Real.log 29 := by
  rw [show (145 : ℝ) = 5 * 29 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_twentynine_gt : 3.36729582 < Real.log 29 := by
  have h := pade_le_log_sub_log (a := 144) (b := 145) (by norm_num) (by norm_num)
  rw [log_145, log_144] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

theorem log_twentynine_lt : Real.log 29 < 3.36729584 := by
  have h := log_sub_log_le_pade (a := 144) (b := 145) (by norm_num) (by norm_num)
  rw [log_145, log_144] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

private lemma log_74 : Real.log 74 = Real.log 2 + Real.log 37 := by
  rw [show (74 : ℝ) = 2 * 37 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private lemma log_75 : Real.log 75 = Real.log 3 + 2 * Real.log 5 := by
  rw [show (75 : ℝ) = 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  norm_num

theorem log_thirtyseven_gt : 3.61091790 < Real.log 37 := by
  have h := log_sub_log_le_pade (a := 74) (b := 75) (by norm_num) (by norm_num)
  rw [log_75, log_74] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

theorem log_thirtyseven_lt : Real.log 37 < 3.61091792 := by
  have h := pade_le_log_sub_log (a := 74) (b := 75) (by norm_num) (by norm_num)
  rw [log_75, log_74] at h
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num at h ⊢
  linarith

/-! ## Digamma values -/

private lemma log_45_8 :
    Real.log (45 / 8) = 2 * Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), log_eight,
    show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

theorem dg_five_eighths_gt : -1.45272 < dg (5 / 8) := by
  have h := dg_lower' (x := 5 / 8) (by norm_num) 5
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num [Finset.sum_range_succ, log_45_8] at h ⊢
  linarith

theorem dg_five_eighths_lt : dg (5 / 8) < -1.45270 := by
  have h := dg_upper'' (x := 5 / 8) (by norm_num) 5
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num [Finset.sum_range_succ, log_45_8] at h ⊢
  linarith

theorem dg_101_100_gt : -0.56090 < dg (101 / 100) := by
  have h := dg_lower' (x := 101 / 100) (by norm_num) 4
  have hp := pade_le_log_sub_log (a := 5) (b := 501 / 100) (by norm_num) (by norm_num)
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num [Finset.sum_range_succ] at h hp ⊢
  linarith

theorem dg_101_100_lt : dg (101 / 100) < -0.56088 := by
  have h := dg_upper'' (x := 101 / 100) (by norm_num) 4
  have hp := log_sub_log_le_pade (a := 5) (b := 501 / 100) (by norm_num) (by norm_num)
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num [Finset.sum_range_succ] at h hp ⊢
  linarith

private lemma log_9_2 : Real.log (9 / 2) = 2 * Real.log 3 - Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem dg_21_40_gt : -1.84518 < dg (21 / 40) := by
  have h := dg_lower' (x := 21 / 40) (by norm_num) 4
  have hp := pade_le_log_sub_log (a := 9 / 2) (b := 181 / 40) (by norm_num) (by norm_num)
  rw [log_9_2] at hp
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num [Finset.sum_range_succ] at h hp ⊢
  linarith

theorem dg_21_40_lt : dg (21 / 40) < -1.84515 := by
  have h := dg_upper'' (x := 21 / 40) (by norm_num) 4
  have hp := log_sub_log_le_pade (a := 9 / 2) (b := 181 / 40) (by norm_num) (by norm_num)
  rw [log_9_2] at hp
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num [Finset.sum_range_succ] at h hp ⊢
  linarith

private lemma log_48_5 : Real.log (48 / 5) = 4 * Real.log 2 + Real.log 3 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (48 : ℝ) = 2 ^ 4 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

theorem dg_three_fifths_gt : -1.540621 < dg (3 / 5) := by
  have h := dg_lower' (x := 3 / 5) (by norm_num) 9
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num [Finset.sum_range_succ, log_48_5] at h ⊢
  linarith

theorem dg_three_fifths_lt : dg (3 / 5) < -1.540619 := by
  have h := dg_upper'' (x := 3 / 5) (by norm_num) 9
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  norm_num [Finset.sum_range_succ, log_48_5] at h ⊢
  linarith

private lemma log_105_16 :
    Real.log (105 / 16) = Real.log 3 + Real.log 5 + Real.log 7 - 4 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (105 : ℝ) = 3 * 5 * 7 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num

theorem dg_nine_sixteenths_gt : -1.684431 < dg (9 / 16) := by
  have h := dg_lower' (x := 9 / 16) (by norm_num) 6
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  have h7 := log_seven_gt
  norm_num [Finset.sum_range_succ, log_105_16] at h h7 ⊢
  linarith

theorem dg_nine_sixteenths_lt : dg (9 / 16) < -1.684425 := by
  have h := dg_upper'' (x := 9 / 16) (by norm_num) 6
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  have h7 := log_seven_lt
  norm_num [Finset.sum_range_succ, log_105_16] at h h7 ⊢
  linarith

/-! ## `log Γ` values -/

private lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

private lemma log_Gamma_101_100_rec :
    Real.log (Real.Gamma (501 / 100)) = Real.log (Real.Gamma (101 / 100)) +
      (Real.log (101 / 100) + Real.log (201 / 100) + Real.log (301 / 100)
        + Real.log (401 / 100)) := by
  have hrec := log_Gamma_add_nat (x := 101 / 100) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at hrec
  linarith

theorem lg_101_100_gt : -0.005691 < Real.log (Real.Gamma (101 / 100)) := by
  have hrec := log_Gamma_101_100_rec
  have hst := stirling_le_log_Gamma' (x := 501 / 100) (by norm_num)
  have p1 := log_sub_log_le_pade (a := 1) (b := 101 / 100) (by norm_num) (by norm_num)
  have p2 := log_sub_log_le_pade (a := 2) (b := 201 / 100) (by norm_num) (by norm_num)
  have p3 := log_sub_log_le_pade (a := 3) (b := 301 / 100) (by norm_num) (by norm_num)
  have p4 := log_sub_log_le_pade (a := 4) (b := 401 / 100) (by norm_num) (by norm_num)
  have p5 := pade_le_log_sub_log (a := 5) (b := 501 / 100) (by norm_num) (by norm_num)
  rw [log_four] at p4
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  have hpi := log_two_pi_gt
  norm_num at hst p1 p2 p3 p4 p5 hpi ⊢
  linarith

theorem lg_101_100_lt : Real.log (Real.Gamma (101 / 100)) < -0.005668 := by
  have hrec := log_Gamma_101_100_rec
  have hst := log_Gamma_le_stirling (x := 501 / 100) (by norm_num)
  have p1 := pade_le_log_sub_log (a := 1) (b := 101 / 100) (by norm_num) (by norm_num)
  have p2 := pade_le_log_sub_log (a := 2) (b := 201 / 100) (by norm_num) (by norm_num)
  have p3 := pade_le_log_sub_log (a := 3) (b := 301 / 100) (by norm_num) (by norm_num)
  have p4 := pade_le_log_sub_log (a := 4) (b := 401 / 100) (by norm_num) (by norm_num)
  have p5 := log_sub_log_le_pade (a := 5) (b := 501 / 100) (by norm_num) (by norm_num)
  rw [log_four] at p4
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  have hpi := log_two_pi_lt
  norm_num at hst p1 p2 p3 p4 p5 hpi ⊢
  linarith

private lemma log_5_8 : Real.log (5 / 8) = Real.log 5 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), log_eight]

private lemma log_13_8 : Real.log (13 / 8) = Real.log 13 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), log_eight]

private lemma log_21_8 : Real.log (21 / 8) = Real.log 3 + Real.log 7 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), log_eight, show (21 : ℝ) = 3 * 7 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]

private lemma log_29_8 : Real.log (29 / 8) = Real.log 29 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), log_eight]

private lemma log_37_8 : Real.log (37 / 8) = Real.log 37 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), log_eight]

private lemma log_Gamma_five_eighths_rec :
    Real.log (Real.Gamma (45 / 8)) = Real.log (Real.Gamma (5 / 8)) +
      (Real.log 5 + Real.log 13 + Real.log 3 + Real.log 7 + Real.log 29 + Real.log 37
        - 15 * Real.log 2) := by
  have hrec := log_Gamma_add_nat (x := 5 / 8) (by norm_num) 5
  norm_num [Finset.sum_range_succ, log_5_8, log_13_8, log_21_8, log_29_8, log_37_8] at hrec
  linarith

theorem lg_five_eighths_gt : 0.360828 < Real.log (Real.Gamma (5 / 8)) := by
  have hrec := log_Gamma_five_eighths_rec
  have hst := stirling_le_log_Gamma' (x := 45 / 8) (by norm_num)
  rw [log_45_8] at hst
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  have h7 := log_seven_lt
  have h13 := log_thirteen_lt
  have h29 := log_twentynine_lt
  have h37 := log_thirtyseven_lt
  have hpi := log_two_pi_gt
  norm_num at hst h7 h13 h29 h37 hpi ⊢
  linarith

theorem lg_five_eighths_lt : Real.log (Real.Gamma (5 / 8)) < 0.360846 := by
  have hrec := log_Gamma_five_eighths_rec
  have hst := log_Gamma_le_stirling (x := 45 / 8) (by norm_num)
  rw [log_45_8] at hst
  obtain ⟨h2l, h2u, h3l, h3u, h5l, h5u⟩ := log_two_three_five_bounds
  have h7 := log_seven_gt
  have h13 := log_thirteen_gt
  have h29 := log_twentynine_gt
  have h37 := log_thirtyseven_gt
  have hpi := log_two_pi_lt
  norm_num at hst h7 h13 h29 h37 hpi ⊢
  linarith

end CMClassNumber
