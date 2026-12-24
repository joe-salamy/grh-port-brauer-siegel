module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.Defs
public import ClaimProof.CMClassNumber.XiBasic
public import ClaimProof.CMClassNumber.ZetaReal
public import ClaimProof.CMClassNumber.GammaLowerA

@[expose] public section

/-!
# Lower bound for `ξ_K` far to the right, and boundedness of `ξ_K(x-a)/ξ_K(x)` on the real axis
-/

noncomputable section
open NumberField Filter

namespace CMClassNumber

variable (K : Type) [Field K] [NumberField K]

/-- `|d_K|` as a real number. -/
def absDiscrR : ℝ := ((|discr K| : ℤ) : ℝ)

lemma one_le_absDiscrR : 1 ≤ absDiscrR K := by
  unfold absDiscrR
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

lemma norm_discr_cpow (s : ℂ) :
    ‖(((|discr K| : ℤ) : ℂ)) ^ (s / 2)‖ = absDiscrR K ^ (s.re / 2) := by
  have h0 : 0 < absDiscrR K := lt_of_lt_of_le one_pos (one_le_absDiscrR K)
  have h : (((|discr K| : ℤ) : ℂ)) = ((absDiscrR K : ℝ) : ℂ) := by
    unfold absDiscrR; exact (Complex.ofReal_intCast _).symm
  rw [h, Complex.norm_cpow_eq_rpow_re_of_pos h0]
  simp

lemma norm_zetaGammaFactor (s : ℂ) :
    ‖DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s‖ =
      absDiscrR K ^ (s.re / 2) *
        ‖Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
          Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K‖ := by
  unfold DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor
  rw [mul_assoc, norm_mul, norm_discr_cpow]

/-- Lower bound for `ξ_K` far to the right, with every input as an explicit hypothesis. -/
theorem xi_lower_of_hyps
    (hxi : ∀ s : ℂ, 1 < s.re → xi K s = s * (s - 1) *
      (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s))
    (hz : ∀ s : ℂ, 1 < s.re → ‖dedekindZeta K s - 1‖ ≤ zetaR K s.re - 1)
    (ht : Tendsto (zetaR K) atTop (nhds 1))
    (hΓ : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → Real.exp (-(C * (1 + ‖s‖))) ≤
      ‖Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K‖) :
    ∃ σ₀ C c : ℝ, c < 2 ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      Real.exp (-(C * (1 + ‖s‖ ^ c))) ≤ ‖xi K s‖ := by
  obtain ⟨C, hC⟩ := hΓ
  have hev : ∀ᶠ x in atTop, zetaR K x < 3 / 2 := ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  refine ⟨max X 2, |C| + Real.log 2, 1, by norm_num, fun s hs => ?_⟩
  have hs2 : 2 ≤ s.re := le_trans (le_max_right _ _) hs
  have hsX : X ≤ s.re := le_trans (le_max_left _ _) hs
  have hζ : 1 / 2 ≤ ‖dedekindZeta K s‖ := by
    have h1 := hz s (by linarith)
    have h2 := hX s.re hsX
    have h3 := norm_le_insert' (1 : ℂ) (dedekindZeta K s)
    rw [norm_one, norm_sub_rev] at h3
    linarith
  have hs_norm : 1 ≤ ‖s‖ := le_trans (by linarith) (Complex.re_le_norm s)
  have hs1_norm : 1 ≤ ‖s - 1‖ := by
    have h := Complex.re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at h
    linarith
  have hD : 1 ≤ absDiscrR K ^ (s.re / 2) :=
    Real.one_le_rpow (one_le_absDiscrR K) (by linarith)
  have hG := hC s hs2
  rw [hxi s (by linarith), norm_mul, norm_mul, norm_mul, norm_zetaGammaFactor]
  have hexp : Real.exp (-((|C| + Real.log 2) * (1 + ‖s‖ ^ (1 : ℝ)))) ≤
      Real.exp (-(C * (1 + ‖s‖))) * (1 / 2) := by
    rw [Real.rpow_one]
    have h : Real.exp (-(C * (1 + ‖s‖))) * (1 / 2) =
        Real.exp (-(C * (1 + ‖s‖)) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]; ring
    rw [h]
    apply Real.exp_le_exp.2
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hns : 0 ≤ ‖s‖ := norm_nonneg s
    have habs := le_abs_self C
    nlinarith [mul_le_mul_of_nonneg_right habs (by linarith : 0 ≤ 1 + ‖s‖), mul_nonneg hlog hns]
  refine hexp.trans ?_
  have hE : 0 ≤ Real.exp (-(C * (1 + ‖s‖))) := (Real.exp_pos _).le
  calc Real.exp (-(C * (1 + ‖s‖))) * (1 / 2)
      = 1 * 1 * (1 * Real.exp (-(C * (1 + ‖s‖))) * (1 / 2)) := by ring
    _ ≤ ‖s‖ * ‖s - 1‖ * (absDiscrR K ^ (s.re / 2) *
          ‖Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
            Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K‖ * ‖dedekindZeta K s‖) := by
        gcongr

lemma norm_Gammaℝ_ofReal {x : ℝ} (hx : 0 < x) :
    ‖Complex.Gammaℝ (x : ℂ)‖ = Real.pi ^ (-x / 2) * Real.Gamma (x / 2) := by
  have h2 : ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, h2,
    Complex.Gamma_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  congr 2
  simp

lemma norm_Gammaℂ_ofReal {x : ℝ} (hx : 0 < x) :
    ‖Complex.Gammaℂ (x : ℂ)‖ = 2 * (2 * Real.pi) ^ (-x) * Real.Gamma x := by
  have h2 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, Complex.Gamma_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx).le, h2,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

lemma norm_Gammaℝ_sub_le {a x : ℝ} (ha : 0 < a) (hx : a + 4 ≤ x) :
    ‖Complex.Gammaℝ ((x - a : ℝ) : ℂ)‖ ≤ Real.pi ^ (a / 2) * ‖Complex.Gammaℝ (x : ℂ)‖ := by
  rw [norm_Gammaℝ_ofReal (by linarith), norm_Gammaℝ_ofReal (by linarith)]
  have hmono : Real.Gamma ((x - a) / 2) ≤ Real.Gamma (x / 2) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) (by linarith)
  have hpi : Real.pi ^ (-(x - a) / 2) = Real.pi ^ (a / 2) * Real.pi ^ (-x / 2) := by
    rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  rw [hpi, mul_assoc]
  gcongr

lemma norm_Gammaℂ_sub_le {a x : ℝ} (ha : 0 < a) (hx : a + 4 ≤ x) :
    ‖Complex.Gammaℂ ((x - a : ℝ) : ℂ)‖ ≤ (2 * Real.pi) ^ a * ‖Complex.Gammaℂ (x : ℂ)‖ := by
  rw [norm_Gammaℂ_ofReal (by linarith), norm_Gammaℂ_ofReal (by linarith)]
  have hmono : Real.Gamma (x - a) ≤ Real.Gamma x :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) (by linarith)
  have hpi : (2 * Real.pi) ^ (-(x - a)) = (2 * Real.pi) ^ a * (2 * Real.pi) ^ (-x) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [hpi]
  calc 2 * ((2 * Real.pi) ^ a * (2 * Real.pi) ^ (-x)) * Real.Gamma (x - a)
      = (2 * Real.pi) ^ a * (2 * (2 * Real.pi) ^ (-x) * Real.Gamma (x - a)) := by ring
    _ ≤ (2 * Real.pi) ^ a * (2 * (2 * Real.pi) ^ (-x) * Real.Gamma x) := by gcongr

lemma norm_xi_ofReal
    (hxi : ∀ s : ℂ, 1 < s.re → xi K s = s * (s - 1) *
      (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s))
    (hof : ∀ x : ℝ, 1 < x → dedekindZeta K (x : ℂ) = (zetaR K x : ℂ))
    (hone : ∀ x : ℝ, 1 < x → 1 ≤ zetaR K x) {y : ℝ} (hy : 1 < y) :
    ‖xi K (y : ℂ)‖ = y * (y - 1) * (absDiscrR K ^ (y / 2) *
      (‖Complex.Gammaℝ (y : ℂ)‖ ^ InfinitePlace.nrRealPlaces K *
        ‖Complex.Gammaℂ (y : ℂ)‖ ^ InfinitePlace.nrComplexPlaces K) * zetaR K y) := by
  have h1 : ((y : ℂ) - 1) = ((y - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hxi _ (by simpa using hy), hof y hy, norm_mul, norm_mul, norm_mul, norm_zetaGammaFactor,
    norm_mul, norm_pow, norm_pow, h1, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ y), Real.norm_of_nonneg (by linarith : 0 ≤ y - 1),
    Real.norm_of_nonneg (by linarith [hone y hy] : 0 ≤ zetaR K y), Complex.ofReal_re]

/-- Boundedness of `ξ_K(x-a)/ξ_K(x)` on the real axis, with every input as an explicit
hypothesis. -/
theorem xi_real_bdd_of_hyps
    (hxi : ∀ s : ℂ, 1 < s.re → xi K s = s * (s - 1) *
      (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s))
    (hof : ∀ x : ℝ, 1 < x → dedekindZeta K (x : ℂ) = (zetaR K x : ℂ))
    (hone : ∀ x : ℝ, 1 < x → 1 ≤ zetaR K x)
    (hanti : AntitoneOn (zetaR K) (Set.Ioi 1)) :
    ∀ a : ℝ, 0 < a → ∃ M X : ℝ, ∀ x : ℝ, X ≤ x →
      ‖xi K ((x - a : ℝ) : ℂ)‖ ≤ M * ‖xi K (x : ℂ)‖ := by
  intro a ha
  refine ⟨(Real.pi ^ (a / 2)) ^ InfinitePlace.nrRealPlaces K *
    ((2 * Real.pi) ^ a) ^ InfinitePlace.nrComplexPlaces K * zetaR K 2, a + 4, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hxa1 : 1 < x - a := by linarith
  rw [norm_xi_ofReal K hxi hof hone hxa1, norm_xi_ofReal K hxi hof hone hx1]
  have hGR := norm_Gammaℝ_sub_le ha hx
  have hGC := norm_Gammaℂ_sub_le ha hx
  have hz : zetaR K (x - a) ≤ zetaR K 2 :=
    hanti (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 hxa1) (by linarith)
  have hzx := hone x hx1
  have hzxa := hone (x - a) hxa1
  have hz2 := hone 2 (by norm_num)
  have hzz : zetaR K (x - a) ≤ zetaR K 2 * zetaR K x := by nlinarith
  have hD : absDiscrR K ^ ((x - a) / 2) ≤ absDiscrR K ^ (x / 2) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_absDiscrR K) (by linarith)
  have hD0 : 0 ≤ absDiscrR K ^ ((x - a) / 2) :=
    Real.rpow_nonneg (le_trans zero_le_one (one_le_absDiscrR K)) _
  have hDpos : 0 < absDiscrR K := lt_of_lt_of_le one_pos (one_le_absDiscrR K)
  have h0 : 0 ≤ x - a := by linarith
  have h1 : 0 ≤ x - a - 1 := by linarith
  have h2 : 0 ≤ zetaR K (x - a) := by linarith
  have hxx : x - a ≤ x := by linarith
  have hxx1 : x - a - 1 ≤ x - 1 := by linarith
  have hx0 : 0 ≤ x := by linarith
  calc (x - a) * (x - a - 1) * (absDiscrR K ^ ((x - a) / 2) *
        (‖Complex.Gammaℝ ((x - a : ℝ) : ℂ)‖ ^ InfinitePlace.nrRealPlaces K *
          ‖Complex.Gammaℂ ((x - a : ℝ) : ℂ)‖ ^ InfinitePlace.nrComplexPlaces K) *
          zetaR K (x - a))
      ≤ x * (x - 1) * (absDiscrR K ^ (x / 2) *
        ((Real.pi ^ (a / 2) * ‖Complex.Gammaℝ (x : ℂ)‖) ^ InfinitePlace.nrRealPlaces K *
          ((2 * Real.pi) ^ a * ‖Complex.Gammaℂ (x : ℂ)‖) ^ InfinitePlace.nrComplexPlaces K) *
          (zetaR K 2 * zetaR K x)) := by
        gcongr
    _ = _ := by ring

theorem xi_lower_of
    (hΓ : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → Real.exp (-(C * (1 + ‖s‖))) ≤
      ‖Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K‖) :
    ∃ σ₀ C c : ℝ, c < 2 ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      Real.exp (-(C * (1 + ‖s‖ ^ c))) ≤ ‖xi K s‖ :=
  xi_lower_of_hyps K (fun _ hs => xi_eq_of_one_lt_re K hs)
    (fun _ hs => norm_dedekindZeta_sub_one_le K hs) (tendsto_zetaR_atTop K) hΓ

theorem xi_real_bdd : ∀ a : ℝ, 0 < a → ∃ M X : ℝ, ∀ x : ℝ, X ≤ x →
    ‖xi K ((x - a : ℝ) : ℂ)‖ ≤ M * ‖xi K (x : ℂ)‖ :=
  xi_real_bdd_of_hyps K (fun _ hs => xi_eq_of_one_lt_re K hs)
    (fun _ hx => dedekindZeta_ofReal K hx) (fun _ hx => one_le_zetaR K hx) (zetaR_antitoneOn K)

theorem xi_lower : ∃ σ₀ C c : ℝ, c < 2 ∧ ∀ s : ℂ, σ₀ ≤ s.re →
    Real.exp (-(C * (1 + ‖s‖ ^ c))) ≤ ‖xi K s‖ :=
  xi_lower_of K (GammaLowerA.exists_Gamma_factor_lower _ _)

end CMClassNumber
