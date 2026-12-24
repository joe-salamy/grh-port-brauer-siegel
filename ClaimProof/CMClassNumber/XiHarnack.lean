module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs
public import ClaimProof.CMClassNumber.XiBasic
public import ClaimProof.CMClassNumber.XiReal
public import ClaimProof.CMClassNumber.Bridge
public import ClaimProof.CMClassNumber.XiLower
public import ClaimProof.CMClassNumber.PLA
public import ClaimProof.CMClassNumber.SchwarzPickA
public import ClaimProof.CMClassNumber.RealHarnack

@[expose] public section

/-!
# GRH ⇒ Harnack inequalities for `S K = ξ_K'/ξ_K` on `(1/2, ∞)`

Integration of Phragmén–Lindelöf (`PLA`), Schwarz–Pick on a half-plane (`SchwarzPickA`) and the real
Harnack lemmas (`RealHarnack`) for the completed zeta function `xi K`.  GRH enters only as the
hypothesis `hK : ZetaGRH K`.
-/

noncomputable section
open NumberField

namespace CMClassNumber

variable (K : Type) [Field K] [NumberField K]

/-- Under GRH, `Re (ξ'/ξ) ≥ 0` on `Re s > 1/2`. -/
theorem re_logDeriv_xi_nonneg (hK : ZetaGRH K) :
    ∀ s : ℂ, 1 / 2 < s.re → 0 ≤ (deriv (xi K) s / xi K s).re :=
  PLA.re_logDeriv_nonneg_of_xiLike (differentiable_xi K) (xi_one_sub K) (xi_conj K)
    (fun _ hs => xi_ne_zero K hK hs) (xi_growth K) (xi_lower K) (xi_real_bdd K)

/-- `ξ_K` does not vanish on the real half-line `(1/2, ∞)` under GRH. -/
theorem xiR_ne_zero_of_half_lt (hK : ZetaGRH K) {x : ℝ} (hx : 1 / 2 < x) : xiR K x ≠ 0 := by
  intro h
  refine xi_ne_zero K hK (s := (x : ℂ)) (by simpa using hx) ?_
  rw [xi_ofReal, h, Complex.ofReal_zero]

theorem continuous_xiR : Continuous (xiR K) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_xiR K x).continuousAt

/-- Under GRH, `ξ_K` is positive on the real half-line `(1/2, ∞)`. -/
theorem xiR_pos_of_half_lt (hK : ZetaGRH K) {x : ℝ} (hx : 1 / 2 < x) : 0 < xiR K x := by
  by_contra hneg
  have hle : xiR K x ≤ 0 := not_lt.mp hneg
  have h2 : 0 < xiR K (max x 2) := xiR_pos K (lt_of_lt_of_le (by norm_num) (le_max_right x 2))
  have hmem : (0 : ℝ) ∈ Set.Icc (xiR K x) (xiR K (max x 2)) := ⟨hle, h2.le⟩
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (le_max_left x 2)
    (continuous_xiR K).continuousOn hmem
  exact xiR_ne_zero_of_half_lt K hK (lt_of_lt_of_le hx ht.1) ht0

/-- The logarithmic derivative `ξ'/ξ` is holomorphic on `Re s > 1/2` under GRH. -/
theorem differentiableOn_logDeriv_xi (hK : ZetaGRH K) :
    DifferentiableOn ℂ (fun s => deriv (xi K) s / xi K s) {z : ℂ | (1 / 2 : ℝ) < z.re} :=
  fun z hz => ((((differentiable_xi K).analyticAt z).deriv.differentiableAt).div
    (differentiable_xi K z) (xi_ne_zero K hK hz)).differentiableWithinAt

theorem S_eq_re_fun : S K = fun x : ℝ => ((fun s => deriv (xi K) s / xi K s) (x : ℂ)).re :=
  funext fun x => S_eq_re K x

theorem S_nonneg (hK : ZetaGRH K) {x : ℝ} (hx : 1 / 2 < x) : 0 ≤ S K x := by
  rw [S_eq_re]
  exact re_logDeriv_xi_nonneg K hK _ (by simpa using hx)

/-- `S K` is differentiable on `(1/2, ∞)`, with derivative `Re (ξ'/ξ)'`. -/
theorem hasDerivAt_S (hK : ZetaGRH K) {x : ℝ} (hx : 1 / 2 < x) :
    HasDerivAt (S K) (deriv (fun s => deriv (xi K) s / xi K s) (x : ℂ)).re x := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : (x : ℂ) ∈ {z : ℂ | (1 / 2 : ℝ) < z.re} := by simpa using hx
  have hd : HasDerivAt (fun s => deriv (xi K) s / xi K s)
      (deriv (fun s => deriv (xi K) s / xi K s) (x : ℂ)) (x : ℂ) :=
    ((differentiableOn_logDeriv_xi K hK).differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
  rw [S_eq_re_fun]
  exact hd.real_of_complex

/-- Schwarz–Pick for `S K`: `|S'(x)| ≤ S(x)/(x - 1/2)` on `(1/2, ∞)` under GRH. -/
theorem abs_deriv_S_le (hK : ZetaGRH K) {x : ℝ} (hx : 1 / 2 < x) :
    |deriv (S K) x| ≤ S K x / (x - 1 / 2) := by
  have hmem : (1 / 2 : ℝ) < ((x : ℂ)).re := by simpa using hx
  have h := SchwarzPickA.norm_deriv_le_of_re_nonneg (differentiableOn_logDeriv_xi K hK)
    (re_logDeriv_xi_nonneg K hK) hmem
  rw [(hasDerivAt_S K hK hx).deriv, S_eq_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa using h

/-- Harnack inequalities for `S K` on `(1/2, ∞)` under GRH. -/
theorem S_harnack (hK : ZetaGRH K) {x y : ℝ} (hx : 1 / 2 < x) (hxy : x ≤ y) :
    (x - 1 / 2) * S K y ≤ (y - 1 / 2) * S K x ∧ (x - 1 / 2) * S K x ≤ (y - 1 / 2) * S K y :=
  harnack_of_deriv_bound (T := S K) (c := 1 / 2)
    (fun _ ht => (hasDerivAt_S K hK ht).differentiableAt) (fun _ ht => S_nonneg K hK ht)
    (fun _ ht => abs_deriv_S_le K hK ht) hx hxy

theorem hasDerivAt_log_xiR (hK : ZetaGRH K) {x : ℝ} (hx : 1 / 2 < x) :
    HasDerivAt (fun t => Real.log (xiR K t)) (S K x) x := by
  have h := (hasDerivAt_xiR K x).log (xiR_pos_of_half_lt K hK hx).ne'
  rw [S, (hasDerivAt_xiR K x).deriv]
  exact h

theorem log_xiR_upper (hK : ZetaGRH K) {y : ℝ} (hy : 1 ≤ y) :
    Real.log (xiR K y) - Real.log (xiR K 1) ≤ (y - 1 / 2) * Real.log (2 * y - 1) * S K y :=
  integrated_upper_half (L := fun t => Real.log (xiR K t)) (T := S K)
    (fun _ ht => hasDerivAt_log_xiR K hK ht) (fun _ _ ht hty => S_harnack K hK ht hty) hy

theorem log_xiR_lower (hK : ZetaGRH K) {y : ℝ} (hy : 1 ≤ y) :
    y * (y - 1) / (2 * y - 1) * S K y ≤ Real.log (xiR K y) - Real.log (xiR K 1) :=
  integrated_lower_half (L := fun t => Real.log (xiR K t)) (T := S K)
    (fun _ ht => hasDerivAt_log_xiR K hK ht) (fun _ _ ht hty => S_harnack K hK ht hty) hy

end CMClassNumber

