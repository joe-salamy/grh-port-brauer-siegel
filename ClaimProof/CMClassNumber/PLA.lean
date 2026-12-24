module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.PLA.Shift
public import ClaimProof.CMClassNumber.PLA.Deriv

@[expose] public section

/-!
# PLA: Phragmén–Lindelöf for xi-like entire functions

For an entire function `E` with `E (1 - s) = E s`, real on the real axis, zero-free on
`Re s > 1/2`, of order `< 2` with a matching lower bound far to the right and with
`E (x - a) = O(E x)` on the real axis: `‖E (s - a)‖ ≤ ‖E s‖` for `Re s ≥ 1/2 + a/2`, and
`Re (E'/E) ≥ 0` on `Re s > 1/2`.
-/

namespace CMClassNumber.PLA

theorem norm_shift_le_of_xiLike {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hFE : ∀ s, E (1 - s) = E s)
    (hconj : ∀ s, E ((starRingEnd ℂ) s) = (starRingEnd ℂ) (E s))
    (hne : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0)
    (hup : ∃ C c : ℝ, c < 2 ∧ ∀ s : ℂ, ‖E s‖ ≤ Real.exp (C * (1 + ‖s‖ ^ c)))
    (hlow : ∃ σ₀ C c : ℝ, c < 2 ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      Real.exp (-(C * (1 + ‖s‖ ^ c))) ≤ ‖E s‖)
    (hbdd : ∀ a : ℝ, 0 < a → ∃ M X : ℝ, ∀ x : ℝ, X ≤ x →
      ‖E ((x - a : ℝ) : ℂ)‖ ≤ M * ‖E (x : ℂ)‖) :
    ∀ a : ℝ, 0 < a → ∀ s : ℂ, 1 / 2 + a / 2 ≤ s.re → ‖E (s - a)‖ ≤ ‖E s‖ :=
  fun a ha => norm_shift_le_of_growth hE hFE hconj hne ha
    (growth_of_xiLike hE hne hup hlow ha) (hbdd a ha)

theorem re_logDeriv_nonneg_of_xiLike {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hFE : ∀ s, E (1 - s) = E s)
    (hconj : ∀ s, E ((starRingEnd ℂ) s) = (starRingEnd ℂ) (E s))
    (hne : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0)
    (hup : ∃ C c : ℝ, c < 2 ∧ ∀ s : ℂ, ‖E s‖ ≤ Real.exp (C * (1 + ‖s‖ ^ c)))
    (hlow : ∃ σ₀ C c : ℝ, c < 2 ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      Real.exp (-(C * (1 + ‖s‖ ^ c))) ≤ ‖E s‖)
    (hbdd : ∀ a : ℝ, 0 < a → ∃ M X : ℝ, ∀ x : ℝ, X ≤ x →
      ‖E ((x - a : ℝ) : ℂ)‖ ≤ M * ‖E (x : ℂ)‖) :
    ∀ s : ℂ, 1 / 2 < s.re → 0 ≤ (deriv E s / E s).re :=
  re_logDeriv_nonneg_of_shift hE (norm_shift_le_of_xiLike hE hFE hconj hne hup hlow hbdd)

end CMClassNumber.PLA
