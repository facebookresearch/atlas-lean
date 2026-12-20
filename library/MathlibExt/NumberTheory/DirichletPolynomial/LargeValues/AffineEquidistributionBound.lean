/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionMain

/-!
# Integrating the pointwise bound for $|\hat g|^2$

This file integrates the pointwise bound for $|\hat g(\xi)|^2$ in the proof of Lemma 9.2 of [Guth
and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues], leaving
four pieces: the frequencies near $0$, the main term $\int \Omega |\Phi|^2$ near the non-zero
integers, and two tails controlled by the decay of $\hat f$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

private theorem omegaFun_le {L : ℝ} (hL : 0 ≤ L) (M₃ : ℝ) (k : ℕ) (hM : 0 ≤ M₃) (ζ : ℝ) :
    omegaFun L M₃ k ζ ≤ 2 * ⌈4 * L⌉ + 1 := by
  unfold omegaFun
  refine (Finset.sum_le_card_nsmul _ _ 1 fun ℓ _ => ?_).trans ?_
  · exact (mul_le_mul (symBump_le_one _) (chiFun_le_one hM _) (chiFun_nonneg hM _)
      zero_le_one).trans_eq (one_mul 1)
  · rw [nsmul_eq_mul, mul_one, Int.card_Icc]
    rcases le_or_gt 0 ⌈4 * L⌉ with h | h
    · have e : ((⌈4 * L⌉ + 1 - -⌈4 * L⌉).toNat : ℝ) = ((2 * ⌈4 * L⌉ + 1 : ℤ) : ℝ) := by
        rw [show ⌈4 * L⌉ + 1 - -⌈4 * L⌉ = 2 * ⌈4 * L⌉ + 1 by ring]
        have : 0 ≤ 2 * ⌈4 * L⌉ + 1 := by omega
        exact_mod_cast Int.toNat_of_nonneg this
      rw [e]
      push_cast
      rfl
    · exact absurd h (not_lt.mpr (Int.ceil_nonneg (by linarith)))

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

/-- **The four pieces.** Under the hypotheses of the pointwise bound, with $L, \Xi > 0$,
$1 \le M_1, M_2, M_3$, natural $j$ and $D = |A_{j+1}| T^{\theta} T^{j+1} S$, the integral of
squared sums of affine images is at most $2C_P^2 M_3^2$ times
$$(4M_1 + 1)^2 \Phi_0^2 \frac{2\pi M_1}{M_3} + 4 W_0 \int \Omega' |\Phi|^2
+ W_0 (4M_1 + 1) E_L + (4M_1 + 1)^2 (2\lceil 4L \rceil + 2) E_{\Xi},$$
where $\Omega' = \mathbf 1[L \ge 1/2]\Omega$,
$E_L = 2M_2^2 D^2 (M_2 L)^{-2j} \pi / L$ and
$E_{\Xi} = 2M_2^2 D^2 (2M_1/(M_2\Xi))^{2j} \pi/\Xi$. -/
public theorem affineIntegral_le_pieces (h : AffineHyp c θ A T S f) (hc : 1 ≤ c) {k : ℕ}
    (hk : 2 ≤ k) {CP ε C : ℝ}
    (hP : ∀ (L α : ℝ) (s : Finset ℤ), 1 ≤ L → (∀ m : ℤ, m ∉ s → symBump (m / L) = 0) →
      (1 + L * |α - round α|) ^ k *
        ‖∑ m ∈ s, (𝐞 (m * α) : ℂ) * (symBump (m / L) : ℂ)‖ ≤ CP * L)
    (hC : ∀ (ξ R : ℝ) (s : Finset ℤ), 0 ≤ R →
      (∀ m ∈ s, ∃ ℓ : ℤ, m * ℓ ≠ 0 ∧ |ξ - m * ℓ| ≤ R) →
      (s.card : ℝ) ≤ (2 * R + 1) * (2 * C * (|ξ| + R) ^ ε))
    (hCP0 : 0 ≤ CP) (hC0 : 0 ≤ C) (hε : 0 ≤ ε) {M₁ M₂ M₃ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hM₃ : 1 ≤ M₃) {τ Ξ L : ℝ} (hτ : 0 ≤ τ) (hΞ : 0 < Ξ) (hL : 0 < L) (j : ℕ) :
    affineIntegral f M₁ M₂ M₃ ≤ 2 * CP ^ 2 * (M₃ : ℝ) ^ 2 *
      ((4 * M₁ + 1) ^ 2 * (M₂ * (2 * M₂ / (M₁ + 1) * ∫ u, f u)) ^ 2 * (2 * M₁ * π / M₃) +
       4 * ((2 * (2 * M₁ * τ / M₃) + 1) * (2 * C * (Ξ + 2 * M₁ * τ / M₃) ^ ε) +
          (4 * M₁ + 1) * ((1 + τ) ^ k)⁻¹) *
         (∫ ζ, (if 1 / 2 ≤ L then omegaFun L M₃ k ζ else 0) * ‖phiFull f M₂ ζ‖ ^ 2) +
       ((2 * (2 * M₁ * τ / M₃) + 1) * (2 * C * (Ξ + 2 * M₁ * τ / M₃) ^ ε) +
          (4 * M₁ + 1) * ((1 + τ) ^ k)⁻¹) * (4 * M₁ + 1) *
         (2 * (M₂ : ℝ) ^ 2 * (|A (j + 1)| * T ^ θ * T ^ (j + 1) * S) ^ 2 *
           (1 / (M₂ * L)) ^ (2 * j) * (π / L)) +
       (4 * M₁ + 1) ^ 2 * (2 * ⌈4 * L⌉ + 2) *
         (2 * (M₂ : ℝ) ^ 2 * (|A (j + 1)| * T ^ θ * T ^ (j + 1) * S) ^ 2 *
           (2 * M₁ / (M₂ * Ξ)) ^ (2 * j) * (π / Ξ))) := by
  set I₁ := (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|) with hI₁
  have hM30 : (0 : ℝ) < M₃ := by exact_mod_cast hM₃
  have hm₁0 : ∀ m₁ ∈ I₁, m₁ ≠ 0 := fun m₁ hm => by
    intro h0
    have := (mem_dyadicShell hm).1
    rw [h0, Int.cast_zero, abs_zero] at this
    linarith [Nat.cast_nonneg (α := ℝ) M₁]
  have hm₁abs : ∀ m₁ ∈ I₁, (M₁ : ℝ) + 1 ≤ |(m₁ : ℝ)| ∧ |(m₁ : ℝ)| ≤ 2 * M₁ := fun m₁ hm => by
    refine ⟨?_, (mem_dyadicShell hm).2⟩
    have := (Finset.mem_filter.mp hm).2
    have : (M₁ : ℤ) + 1 ≤ |m₁| := by omega
    exact_mod_cast this
  set Φ₀ := (M₂ : ℝ) * (2 * M₂ / (M₁ + 1) * ∫ u, f u) with hΦ₀
  set W₀ := (2 * (2 * M₁ * τ / M₃) + 1) * (2 * C * (Ξ + 2 * M₁ * τ / M₃) ^ ε) +
    (4 * M₁ + 1) * ((1 + τ) ^ k)⁻¹ with hW₀
  have hW₀0 : 0 ≤ W₀ := by positivity
  set Ω' : ℝ → ℝ := fun ζ => if 1 / 2 ≤ L then omegaFun L M₃ k ζ else 0 with hΩ'
  set Ωb : ℝ := 2 * ⌈4 * L⌉ + 1 with hΩb
  have hΩ'0 : ∀ ζ, 0 ≤ Ω' ζ := fun ζ => by
    simp only [hΩ']
    split_ifs
    · exact omegaFun_nonneg hM30.le ζ
    · exact le_rfl
  have hΩ'b : ∀ ζ, Ω' ζ ≤ Ωb := fun ζ => by
    have hb : (0 : ℝ) ≤ Ωb := by
      have := Int.ceil_nonneg (show (0 : ℝ) ≤ 4 * L by linarith)
      have : (0 : ℝ) ≤ ⌈4 * L⌉ := by exact_mod_cast this
      linarith
    simp only [hΩ']
    split_ifs
    · exact omegaFun_le hL.le M₃ k hM30.le ζ
    · exact hb
  have hΩ'c : Continuous Ω' := by
    simp only [hΩ']
    split_ifs
    · exact (integrable_omegaFun hM30 hk).1
    · exact continuous_const
  set a2 : ℤ → ℝ → ℝ := fun m₁ ξ => ‖phiSum f M₂ m₁ ξ‖ ^ 2 with ha2
  have ha20 : ∀ m₁ ξ, 0 ≤ a2 m₁ ξ := fun _ _ => sq_nonneg _
  set D := |A (j + 1)| * T ^ θ * T ^ (j + 1) * S with hD
  set sL : ℤ → Set ℝ := fun m₁ => {ξ : ℝ | L * |(m₁ : ℝ)| < |ξ|} with hsL
  set sΞ : Set ℝ := {ξ : ℝ | Ξ < |ξ|} with hsΞ
  have hsLm : ∀ m₁, MeasurableSet (sL m₁) := fun m₁ =>
    measurableSet_lt measurable_const measurable_norm
  have hsΞm : MeasurableSet sΞ := measurableSet_lt measurable_const measurable_norm
  -- integrability of the pieces
  have hχi : ∀ m₁ ∈ I₁, Integrable fun ξ : ℝ => chiFun M₃ k (ξ / m₁) := fun m₁ hm =>
    (integrable_chiFun hM30 hk).1.comp_div (by exact_mod_cast hm₁0 m₁ hm)
  have ha2i : ∀ m₁ ∈ I₁, Integrable (a2 m₁) := fun m₁ hm =>
    h.integrable_normSq_phiSum M₂ (hm₁0 m₁ hm)
  have hΩai : ∀ m₁ ∈ I₁, Integrable fun ξ => Ω' (ξ / m₁) * a2 m₁ ξ := fun m₁ hm =>
    (ha2i m₁ hm).bdd_mul (c := Ωb) (hΩ'c.comp (continuous_id.div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (hΩ'0 _)]
        exact hΩ'b _)
  have hLi : ∀ m₁ ∈ I₁, Integrable ((sL m₁).indicator (a2 m₁)) := fun m₁ hm =>
    (ha2i m₁ hm).indicator (hsLm m₁)
  have hΞi : ∀ m₁ ∈ I₁, Integrable (sΞ.indicator (a2 m₁)) := fun m₁ hm =>
    (ha2i m₁ hm).indicator hsΞm
  -- the majorant
  set V : ℝ → ℝ := fun ξ => 2 * CP ^ 2 * (M₃ : ℝ) ^ 2 *
    ((4 * M₁ + 1) * Φ₀ ^ 2 * ∑ m₁ ∈ I₁, chiFun M₃ k (ξ / m₁) +
      W₀ * ∑ m₁ ∈ I₁, Ω' (ξ / m₁) * a2 m₁ ξ + W₀ * ∑ m₁ ∈ I₁, (sL m₁).indicator (a2 m₁) ξ +
      (4 * M₁ + 1) * (Ωb + 1) * ∑ m₁ ∈ I₁, sΞ.indicator (a2 m₁) ξ) with hV
  have hUV : ∀ ξ, ‖𝓕 (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ)) ξ‖ ^ 2 ≤ V ξ := by
    intro ξ
    have hN := h.normSq_fourier_le (M₂ := M₂) hP hC hCP0 hC0 hε hM₁ hM₃ hτ hΞ.le L ξ
    rw [← hΦ₀, ← hW₀] at hN
    refine hN.trans ?_
    rw [hV]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hX : (W₀ + (4 * M₁ + 1) * (if Ξ < |ξ| then 1 else 0)) *
        ∑ m₁ ∈ I₁, ((if 1 / 2 ≤ L then omegaFun L M₃ k (ξ / m₁) else 0) +
          (if L < |ξ / m₁| then 1 else 0)) * ‖phiSum f M₂ m₁ ξ‖ ^ 2 ≤
        W₀ * ∑ m₁ ∈ I₁, Ω' (ξ / m₁) * a2 m₁ ξ + W₀ * ∑ m₁ ∈ I₁, (sL m₁).indicator (a2 m₁) ξ +
          (4 * M₁ + 1) * (Ωb + 1) * ∑ m₁ ∈ I₁, sΞ.indicator (a2 m₁) ξ := by
      rw [add_mul]
      have e1 : W₀ * ∑ m₁ ∈ I₁, ((if 1 / 2 ≤ L then omegaFun L M₃ k (ξ / m₁) else 0) +
          (if L < |ξ / m₁| then 1 else 0)) * ‖phiSum f M₂ m₁ ξ‖ ^ 2 =
          W₀ * ∑ m₁ ∈ I₁, Ω' (ξ / m₁) * a2 m₁ ξ +
            W₀ * ∑ m₁ ∈ I₁, (sL m₁).indicator (a2 m₁) ξ := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m₁ hm => ?_
        have hm0 : 0 < |(m₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast hm₁0 m₁ hm)
        have hiff : L < |ξ / m₁| ↔ ξ ∈ sL m₁ := by
          simp only [hsL, Set.mem_ofPred_eq]
          rw [abs_div, lt_div_iff₀ hm0]
        by_cases hξ : L < |ξ / m₁|
        · rw [ite_eq_left hξ, Set.indicator_of_mem (hiff.mp hξ)]
          simp only [hΩ', ha2]
          ring
        · rw [ite_eq_right hξ, Set.indicator_of_notMem (fun h' => hξ (hiff.mpr h'))]
          simp only [hΩ', ha2]
          ring
      rw [e1]
      have e2 : (4 * M₁ + 1) * (if Ξ < |ξ| then (1 : ℝ) else 0) *
          ∑ m₁ ∈ I₁, ((if 1 / 2 ≤ L then omegaFun L M₃ k (ξ / m₁) else 0) +
            (if L < |ξ / m₁| then 1 else 0)) * ‖phiSum f M₂ m₁ ξ‖ ^ 2 ≤
          (4 * M₁ + 1) * (Ωb + 1) * ∑ m₁ ∈ I₁, sΞ.indicator (a2 m₁) ξ := by
        by_cases hξ : Ξ < |ξ|
        · rw [ite_eq_left hξ, mul_one]
          have hs : ∑ m₁ ∈ I₁, ((if 1 / 2 ≤ L then omegaFun L M₃ k (ξ / m₁) else 0) +
              (if L < |ξ / m₁| then 1 else 0)) * ‖phiSum f M₂ m₁ ξ‖ ^ 2 ≤
              (Ωb + 1) * ∑ m₁ ∈ I₁, sΞ.indicator (a2 m₁) ξ := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m₁ _ => ?_
            rw [Set.indicator_of_mem (show ξ ∈ sΞ from hξ)]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have h1 := hΩ'b (ξ / m₁)
            have h2 : (if L < |ξ / m₁| then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            simp only [hΩ'] at h1
            linarith
          calc (4 * M₁ + 1) * ∑ m₁ ∈ I₁, ((if 1 / 2 ≤ L then omegaFun L M₃ k (ξ / m₁) else 0) +
                (if L < |ξ / m₁| then 1 else 0)) * ‖phiSum f M₂ m₁ ξ‖ ^ 2
              ≤ (4 * M₁ + 1) * ((Ωb + 1) * ∑ m₁ ∈ I₁, sΞ.indicator (a2 m₁) ξ) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
            _ = _ := by ring
        · rw [ite_eq_right hξ, mul_zero, zero_mul]
          refine mul_nonneg (by
            have : (0 : ℝ) ≤ Ωb := le_trans (hΩ'0 0) (hΩ'b 0)
            positivity) (Finset.sum_nonneg fun m₁ _ =>
              Set.indicator_nonneg (fun ξ _ => ha20 m₁ ξ) _)
      linarith
    linarith
  have hVi : Integrable V := by
    refine Integrable.const_mul ?_ _
    refine (((integrable_finsetSum _ hχi).const_mul _).add
      ((integrable_finsetSum _ hΩai).const_mul _)).add ?_ |>.add ?_
    · exact (integrable_finsetSum _ hLi).const_mul _
    · exact (integrable_finsetSum _ hΞi).const_mul _
  have hc1 : (I₁.card : ℝ) ≤ 4 * M₁ + 1 := card_dyadicShell_le M₁
  have hD0 : 0 ≤ (2 * (M₂ : ℝ) ^ 2 * D ^ 2) := by positivity
  -- the four integrals
  have h1 : ∑ m₁ ∈ I₁, ∫ ξ, chiFun M₃ k (ξ / m₁) ≤ (4 * M₁ + 1) * (2 * M₁ * π / M₃) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * M₁ * π / M₃) fun m₁ hm => ?_).trans ?_
    · rw [Measure.integral_comp_div (chiFun M₃ k) (m₁ : ℝ), smul_eq_mul]
      have hχ := (integrable_chiFun (k := k) hM30 hk).2
      calc |(m₁ : ℝ)| * ∫ t, chiFun M₃ k t ≤ (2 * M₁) * (π / M₃) :=
            mul_le_mul (hm₁abs m₁ hm).2 hχ
              (MeasureTheory.integral_nonneg fun t => chiFun_nonneg hM30.le t)
              (by positivity)
        _ = 2 * M₁ * π / M₃ := by ring
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc1 (by positivity)
  set Q₀ := ∫ ζ, Ω' ζ * ‖phiFull f M₂ ζ‖ ^ 2 with hQ₀
  have hQ₀0 : 0 ≤ Q₀ := MeasureTheory.integral_nonneg fun ζ => mul_nonneg (hΩ'0 ζ) (sq_nonneg _)
  have h2 : ∑ m₁ ∈ I₁, ∫ ξ, Ω' (ξ / m₁) * a2 m₁ ξ ≤ 4 * Q₀ := by
    have e : ∀ m₁ ∈ I₁, ∫ ξ, Ω' (ξ / m₁) * a2 m₁ ξ = 1 / |(m₁ : ℝ)| * Q₀ := fun m₁ hm =>
      integral_weight_normSq_phiSum Ω' M₂ (hm₁0 m₁ hm)
    rw [Finset.sum_congr rfl e]
    refine (Finset.sum_le_card_nsmul _ _ (1 / ((M₁ : ℝ) + 1) * Q₀) fun m₁ hm => ?_).trans ?_
    · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (hm₁abs m₁ hm).1) hQ₀0
    · rw [nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hQ₀0
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
  have h3 : ∑ m₁ ∈ I₁, ∫ ξ, (sL m₁).indicator (a2 m₁) ξ ≤
      (4 * M₁ + 1) * (2 * (M₂ : ℝ) ^ 2 * D ^ 2 * (1 / (M₂ * L)) ^ (2 * j) * (π / L)) := by
    refine (Finset.sum_le_card_nsmul _ _
      (2 * (M₂ : ℝ) ^ 2 * D ^ 2 * (1 / (M₂ * L)) ^ (2 * j) * (π / L)) fun m₁ hm => ?_).trans ?_
    · have hm0 : 0 < |(m₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast hm₁0 m₁ hm)
      have ht := h.integral_tail_phiSum_le hM₂ (hm₁0 m₁ hm) j (Y := L * |(m₁ : ℝ)|)
        (by positivity)
      refine ht.trans ?_
      have e : |(m₁ : ℝ)| / (M₂ * (L * |(m₁ : ℝ)|)) = 1 / (M₂ * L) := by
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div_of_nonneg_left Real.pi_pos.le hL ?_
      have : (1 : ℝ) ≤ |(m₁ : ℝ)| := by linarith [(hm₁abs m₁ hm).1, Nat.cast_nonneg (α := ℝ) M₁]
      nlinarith
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc1 (by positivity)
  have h4 : ∑ m₁ ∈ I₁, ∫ ξ, sΞ.indicator (a2 m₁) ξ ≤
      (4 * M₁ + 1) * (2 * (M₂ : ℝ) ^ 2 * D ^ 2 * (2 * M₁ / (M₂ * Ξ)) ^ (2 * j) * (π / Ξ)) := by
    refine (Finset.sum_le_card_nsmul _ _
      (2 * (M₂ : ℝ) ^ 2 * D ^ 2 * (2 * M₁ / (M₂ * Ξ)) ^ (2 * j) * (π / Ξ)) fun m₁ hm => ?_).trans
      ?_
    · refine (h.integral_tail_phiSum_le hM₂ (hm₁0 m₁ hm) j hΞ).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hD0) (by positivity)
      refine pow_le_pow_left₀ (by positivity) ?_ _
      exact div_le_div_of_nonneg_right (hm₁abs m₁ hm).2 (by positivity)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc1 (by positivity)
  have hintV : ∫ ξ, V ξ = 2 * CP ^ 2 * (M₃ : ℝ) ^ 2 *
      ((4 * M₁ + 1) * Φ₀ ^ 2 * ∑ m₁ ∈ I₁, (∫ ξ, chiFun M₃ k (ξ / m₁)) +
        W₀ * ∑ m₁ ∈ I₁, (∫ ξ, Ω' (ξ / m₁) * a2 m₁ ξ) +
        W₀ * ∑ m₁ ∈ I₁, (∫ ξ, (sL m₁).indicator (a2 m₁) ξ) +
        (4 * M₁ + 1) * (Ωb + 1) * ∑ m₁ ∈ I₁, (∫ ξ, sΞ.indicator (a2 m₁) ξ)) := by
    rw [hV, integral_const_mul]
    congr 1
    have iA := (integrable_finsetSum _ hχi).const_mul ((4 * M₁ + 1) * Φ₀ ^ 2)
    have iB := (integrable_finsetSum _ hΩai).const_mul W₀
    have iC := (integrable_finsetSum _ hLi).const_mul W₀
    have iD := (integrable_finsetSum _ hΞi).const_mul ((4 * M₁ + 1) * (Ωb + 1))
    rw [integral_add (f := fun ξ => (4 * M₁ + 1) * Φ₀ ^ 2 * ∑ m₁ ∈ I₁, chiFun M₃ k (ξ / m₁) +
        W₀ * ∑ m₁ ∈ I₁, Ω' (ξ / m₁) * a2 m₁ ξ + W₀ * ∑ m₁ ∈ I₁, (sL m₁).indicator (a2 m₁) ξ)
        (g := fun ξ => (4 * M₁ + 1) * (Ωb + 1) * ∑ m₁ ∈ I₁, sΞ.indicator (a2 m₁) ξ)
        ((iA.add iB).add iC) iD,
      integral_add (f := fun ξ => (4 * M₁ + 1) * Φ₀ ^ 2 * ∑ m₁ ∈ I₁, chiFun M₃ k (ξ / m₁) +
        W₀ * ∑ m₁ ∈ I₁, Ω' (ξ / m₁) * a2 m₁ ξ)
        (g := fun ξ => W₀ * ∑ m₁ ∈ I₁, (sL m₁).indicator (a2 m₁) ξ) (iA.add iB) iC,
      integral_add (f := fun ξ => (4 * M₁ + 1) * Φ₀ ^ 2 * ∑ m₁ ∈ I₁, chiFun M₃ k (ξ / m₁))
        (g := fun ξ => W₀ * ∑ m₁ ∈ I₁, Ω' (ξ / m₁) * a2 m₁ ξ) iA iB,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ hχi, integral_finsetSum _ hΩai, integral_finsetSum _ hLi,
      integral_finsetSum _ hΞi]
  have hΩb1 : (0 : ℝ) ≤ Ωb + 1 := by
    have : (0 : ℝ) ≤ Ωb := le_trans (hΩ'0 0) (hΩ'b 0)
    linarith
  calc affineIntegral f M₁ M₂ M₃
      ≤ ∫ ξ, ‖𝓕 (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ)) ξ‖ ^ 2 :=
        h.affineIntegral_le_integral_fourier hc M₁ M₂ hM₃
    _ ≤ ∫ ξ, V ξ := integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hVi
        (Eventually.of_forall hUV)
    _ = _ := hintV
    _ ≤ 2 * CP ^ 2 * (M₃ : ℝ) ^ 2 *
      ((4 * M₁ + 1) * Φ₀ ^ 2 * ((4 * M₁ + 1) * (2 * M₁ * π / M₃)) + W₀ * (4 * Q₀) +
        W₀ * ((4 * M₁ + 1) * (2 * (M₂ : ℝ) ^ 2 * D ^ 2 * (1 / (M₂ * L)) ^ (2 * j) * (π / L))) +
        (4 * M₁ + 1) * (Ωb + 1) *
          ((4 * M₁ + 1) * (2 * (M₂ : ℝ) ^ 2 * D ^ 2 * (2 * M₁ / (M₂ * Ξ)) ^ (2 * j) *
            (π / Ξ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 * M₁ + 1) * Φ₀ ^ 2)
        have := mul_le_mul_of_nonneg_left h2 hW₀0
        have := mul_le_mul_of_nonneg_left h3 hW₀0
        have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (4 * M₁ + 1) * (Ωb + 1))
        linarith
    _ = _ := by
        rw [hΩb]
        ring


end AffineHyp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
