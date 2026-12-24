module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.PrimeSumsB
public import ClaimProof.CMClassNumber.DefsTheta

@[expose] public section

/-!
# Comparing `ζ_F` with `ζ_ℚ` on the real axis

For a number field `F` of degree `n` and real `x > 1`:
`log ζ_F(x) ≤ n · log ζ_ℚ(x)` and `Z_F(x) ≤ n · Z_ℚ(x)`.

Each prime `𝔓` of `F` lies over a prime `p` of `𝓞 ℚ` with `N𝔓 = Np ^ f ≥ Np`, and at most `n`
primes lie over `p` (`Σ e f = n`).  The local terms are nonnegative and decreasing in the norm,
so the prime sums of `PrimeSumsB` compare after grouping along `𝔓 ↦ p`.
-/

noncomputable section
open NumberField IsDedekindDomain
open DedekindZetaZeroFree.Odlyzko
open CMClassNumber.PrimeSumsB

namespace CMClassNumber.ZetaCompareA

/-! ### Grouping a sum along a map with bounded fibres -/

open Classical in
/-- If `f a ≤ g (u a)`, `g ≥ 0` and every fibre of `u` has at most `n` elements, then
`Σ f ≤ n · Σ g`. -/
theorem hasSum_le_card_mul {α β : Type*} (u : α → β) (f : α → ℝ) (g : β → ℝ) (n : ℕ)
    (hg : ∀ b, 0 ≤ g b) (hfg : ∀ a, f a ≤ g (u a))
    (hfib : ∀ (b : β) (t : Finset α), (∀ a ∈ t, u a = b) → t.card ≤ n)
    {A B : ℝ} (hf : HasSum f A) (hG : HasSum g B) : A ≤ n * B := by
  refine hasSum_le_of_sum_le hf fun s => ?_
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (u a) := Finset.sum_le_sum fun a _ => hfg a
    _ = ∑ b ∈ s.image u, ∑ a ∈ s with u a = b, g (u a) :=
        (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem u ha) _).symm
    _ ≤ ∑ b ∈ s.image u, (n : ℝ) * g b := by
        refine Finset.sum_le_sum fun b _ => ?_
        have h1 : ∑ a ∈ s with u a = b, g (u a) = ∑ a ∈ s with u a = b, g b :=
          Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        have h2 : ((s.filter (fun a => u a = b)).card : ℝ) ≤ n := by
          exact_mod_cast hfib b _ fun a ha => (Finset.mem_filter.mp ha).2
        exact mul_le_mul_of_nonneg_right h2 (hg b)
    _ = n * ∑ b ∈ s.image u, g b := by rw [Finset.mul_sum]
    _ ≤ n * B :=
        mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun b _ => hg b) hG) (Nat.cast_nonneg n)

/-! ### Monotonicity of the local terms in the norm -/

theorem lf_anti_left {q q' x : ℝ} (hq : 2 ≤ q) (hqq : q ≤ q') (hx : 1 ≤ x) :
    lf q' x ≤ lf q x := by
  unfold lf
  have h1 := rpow_neg_le_half hq hx
  have h2 : q' ^ (-x) ≤ q ^ (-x) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hqq (by linarith)
  have h3 := Real.log_le_log (show 0 < 1 - q ^ (-x) by linarith)
    (show 1 - q ^ (-x) ≤ 1 - q' ^ (-x) by linarith)
  linarith

/-- `u ↦ log u / (u - 1)` is decreasing on `u > 1` (concavity of `log`). -/
theorem log_div_anti {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    Real.log v / (v - 1) ≤ Real.log u / (u - 1) := by
  have hc : ConvexOn ℝ (Set.Ioi 0) (-Real.log) := strictConcaveOn_log_Ioi.concaveOn.neg
  have h := hc.secant_mono (a := 1) (x := u) (y := v) (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hu.ne'
    (hu.trans_le huv).ne' huv
  simp only [Pi.neg_apply, Real.log_one, neg_zero, sub_zero] at h
  rw [neg_div, neg_div] at h
  linarith

theorem zq_anti_left {q q' x : ℝ} (hq : 2 ≤ q) (hqq : q ≤ q') (hx : 0 < x) :
    zq q' x ≤ zq q x := by
  have hq0 : 0 < q := by linarith
  have hq'0 : 0 < q' := by linarith
  have hu : 1 < q ^ x := Real.one_lt_rpow (by linarith) hx
  have huv : q ^ x ≤ q' ^ x := Real.rpow_le_rpow hq0.le hqq hx.le
  have key := log_div_anti hu huv
  rw [Real.log_rpow hq0 x, Real.log_rpow hq'0 x, mul_div_assoc, mul_div_assoc] at key
  unfold zq
  exact le_of_mul_le_mul_left key hx

/-! ### Primes of `F` over primes of `ℚ` -/

variable (F : Type) [Field F] [NumberField F]

/-- The prime of `𝓞 ℚ` below a prime of `𝓞 F`. -/
def below (P : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 ℚ) := P.under (𝓞 ℚ)

theorem liesOver_below (P : HeightOneSpectrum (𝓞 F)) :
    P.asIdeal.LiesOver (below F P).asIdeal := ⟨rfl⟩

theorem norm_below_le (P : HeightOneSpectrum (𝓞 F)) :
    primeIdealNorm ℚ (below F P) ≤ primeIdealNorm F P := by
  unfold primeIdealNorm
  have := liesOver_below F P
  have : P.asIdeal.IsPrime := P.isPrime
  have h := Ideal.absNorm_pow_inertiaDeg (below F P).asIdeal P.asIdeal
  rw [← h]
  exact Nat.le_self_pow (Ideal.inertiaDeg_pos P.asIdeal (𝓞 ℚ)).ne' _

theorem finrank_int (F : Type) [Field F] [NumberField F] :
    Module.finrank (𝓞 ℚ) (𝓞 F) = Module.finrank ℚ F :=
  (IsFractionRing.finrank_eq (𝓞 ℚ) ℚ (𝓞 F) F).symm

theorem fiber_card_le (p : HeightOneSpectrum (𝓞 ℚ)) (t : Finset (HeightOneSpectrum (𝓞 F)))
    (ht : ∀ P ∈ t, below F P = p) : t.card ≤ Module.finrank ℚ F := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  have : p.asIdeal.IsPrime := p.isPrime
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 F)
  rw [finrank_int F] at hsum
  let f : t → p.asIdeal.primesOver (𝓞 F) := fun P =>
    ⟨P.1.asIdeal, P.1.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal (ht P.1 P.2)).symm⟩⟩
  have hf : Function.Injective f := by
    intro P Q h
    have h2 : P.1.asIdeal = Q.1.asIdeal := congrArg Subtype.val h
    exact Subtype.ext (HeightOneSpectrum.ext h2)
  have h1 : t.card ≤ Fintype.card (p.asIdeal.primesOver (𝓞 F)) := by
    rw [← Fintype.card_coe t]
    exact Fintype.card_le_of_injective f hf
  have h2 : Fintype.card (p.asIdeal.primesOver (𝓞 F)) ≤
      ∑ q : p.asIdeal.primesOver (𝓞 F), q.1.ramificationIdx (𝓞 ℚ) * q.1.inertiaDeg (𝓞 ℚ) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q _ => ?_
    have : q.1.IsPrime := q.2.1
    exact Nat.mul_pos (Ideal.ramificationIdx_pos (𝓞 ℚ) q.1) (Ideal.inertiaDeg_pos q.1 (𝓞 ℚ))
  exact h1.trans (h2.trans hsum.le)

/-- Comparison of prime sums of `F` and `ℚ` for a nonnegative decreasing local term. -/
theorem primeSum_le (φ : ℝ → ℝ) (hφ : ∀ q : ℝ, 2 ≤ q → 0 ≤ φ q)
    (hanti : ∀ q q' : ℝ, 2 ≤ q → q ≤ q' → φ q' ≤ φ q) {A B : ℝ}
    (hA : HasSum (fun P : HeightOneSpectrum (𝓞 F) => φ (primeIdealNorm F P)) A)
    (hB : HasSum (fun p : HeightOneSpectrum (𝓞 ℚ) => φ (primeIdealNorm ℚ p)) B) :
    A ≤ (Module.finrank ℚ F : ℝ) * B :=
  hasSum_le_card_mul (below F) _ _ _ (fun p => hφ _ (two_le_norm ℚ p))
    (fun P => hanti _ _ (two_le_norm ℚ _) (by exact_mod_cast norm_below_le F P))
    (fiber_card_le F) hA hB

/-- `log ζ_F(x) ≤ [F:ℚ] · log ζ_ℚ(x)` for real `x > 1`. -/
theorem log_zetaR_le (F : Type) [Field F] [NumberField F] {x : ℝ} (hx : 1 < x) :
    Real.log (zetaR F x) ≤ (Module.finrank ℚ F : ℝ) * Real.log (zetaR ℚ x) :=
  primeSum_le F (fun q => lf q x) (fun _ hq => lf_nonneg hq hx.le)
    (fun _ _ hq hqq => lf_anti_left hq hqq hx.le) (hasSum_lf F hx) (hasSum_lf ℚ hx)

/-- `Z_F(x) ≤ [F:ℚ] · Z_ℚ(x)` for real `x > 1`. -/
theorem Z_le (F : Type) [Field F] [NumberField F] {x : ℝ} (hx : 1 < x) :
    Z F x ≤ (Module.finrank ℚ F : ℝ) * Z ℚ x :=
  primeSum_le F (fun q => zq q x) (fun _ hq => zq_nonneg hq (by linarith))
    (fun _ _ hq hqq => zq_anti_left hq hqq (by linarith)) (hasSum_zq F hx) (hasSum_zq ℚ hx)

end CMClassNumber.ZetaCompareA

end

