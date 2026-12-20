/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxHuxley
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The refined bound for $S_3$

This file proves the refined bound for the piece $S_3$ of the cubic trace
([Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 10.1)][guth2024largevalues]),
$$|S_3| \lessapprox T^2 |W|^{3/2} + T N |W|^{1/2} E(W)^{1/2},$$
from the expansion of $S_3$ (Proposition 7.2), the second and fourth moment bounds for the
exponential sum $R$ and its smoothing $\tilde R$ (Lemmas 8.2 and 8.3), the Fourier decay of
$\psi \tilde R^2$ (Lemma 8.4) and the equidistribution of sums over affine images
(Proposition 9.1).

Following the paper, Cauchy–Schwarz separates $|R(v)|$ from the two factors $\tilde R$; the second
moment of $R$ bounds the first factor, and a second Cauchy–Schwarz reduces the rest to fourth
moments of sums of $\tilde R^2$ over affine images of $v$ (after the change of variables
$u = 1/v$ for the first factor). Once $T$ is large, $\tilde R^2 = f := \psi \tilde R^2$ for a bump
$\psi$ equal to $1$ on the support of $\tilde R$, so these are sums of the type of Proposition 9.1,
after splitting the ranges of summation dyadically. Proposition 9.1 and the moment bounds for
$\tilde R$ then give $M^6 |W|^2 + M^4 E(W)$ up to $T^{O(\eta)}$, and $MN \le T$ concludes. For
bounded $T$ the expansion of $S_3$ is bounded crudely.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open scoped FourierTransform

/-! ### Bumps -/

private theorem symBump_neg (x : ℝ) : symBump (-x) = symBump x := by
  simp only [symBump, abs_neg]

private theorem continuous_symBump : Continuous symBump :=
  Real.smoothTransition.continuous.comp (continuous_const.sub continuous_abs)

private theorem continuous_radialBump (a b : ℝ) : Continuous (radialBump a b) :=
  (Real.smoothTransition.continuous.comp (by fun_prop)).mul
    (Real.smoothTransition.continuous.comp (by fun_prop))

/-! ### The exponential sum $R$ -/

private theorem continuous_expSum_max (W : Finset ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous fun v => expSum W (max v c) := by
  unfold expSum
  refine continuous_finsetSum _ fun t _ => ?_
  refine Continuous.cpow (by fun_prop) continuous_const fun v => ?_
  rw [ofReal_mem_slitPlane]
  exact abs_pos.2 (lt_of_lt_of_le hc (le_max_right v c)).ne'

private theorem continuousOn_expSum (W : Finset ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (expSum W) (Set.Ici c) :=
  (continuous_expSum_max W hc).continuousOn.congr fun v hv => by
    change expSum W v = expSum W (max v c)
    rw [max_eq_left (Set.mem_Ici.1 hv)]

/-! ### The smoothed exponential sum $\tilde R$ -/

-- The integrand defining $\tilde R(u)^2$.
private def kern (W : Finset ℝ) (H B u v : ℝ) : ℝ :=
  B * symBump (B * (u - v) / H) * radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2

private theorem kern_nonneg (W : Finset ℝ) {H B : ℝ} (hB : 0 ≤ B) (u v : ℝ) :
    0 ≤ kern W H B u v := by
  unfold kern
  have := symBump_nonneg (B * (u - v) / H)
  have := radialBump_nonneg (1 / 4) 4 v
  positivity

private theorem kern_eq_max (W : Finset ℝ) (H B u v : ℝ) :
    kern W H B u v = B * symBump (B * (u - v) / H) * radialBump (1 / 4) 4 v *
      ‖expSum W (max v (1 / 16))‖ ^ 2 := by
  unfold kern
  rcases le_or_gt v (1 / 8) with hv | hv
  · rw [radialBump_eq_zero_of_le (by norm_num) (by linarith)]
    simp
  · rw [max_eq_left (by linarith)]

private theorem continuous_kern (W : Finset ℝ) (H B : ℝ) :
    Continuous (Function.uncurry (kern W H B)) := by
  have : Function.uncurry (kern W H B) = fun p : ℝ × ℝ => B * symBump (B * (p.1 - p.2) / H) *
      radialBump (1 / 4) 4 p.2 * ‖expSum W (max p.2 (1 / 16))‖ ^ 2 := by
    funext p; exact kern_eq_max W H B p.1 p.2
  rw [this]
  have h0 : Continuous fun p : ℝ × ℝ => B * (p.1 - p.2) / H := by fun_prop
  have h1 : Continuous fun p : ℝ × ℝ => symBump (B * (p.1 - p.2) / H) :=
    continuous_symBump.comp h0
  have h2 : Continuous fun p : ℝ × ℝ => radialBump (1 / 4) 4 p.2 :=
    (continuous_radialBump (1 / 4) 4).comp continuous_snd
  have h3 : Continuous fun p : ℝ × ℝ => expSum W (max p.2 (1 / 16)) :=
    (continuous_expSum_max W (show (0 : ℝ) < 1 / 16 by norm_num)).comp continuous_snd
  exact ((continuous_const.mul h1).mul h2).mul ((continuous_norm.comp h3).pow 2)

private theorem kern_eq_zero_of_notMem (W : Finset ℝ) (H B u : ℝ) {v : ℝ}
    (hv : v ∉ Set.Icc (1 / 8 : ℝ) 8) : kern W H B u v = 0 := by
  unfold kern
  rcases le_or_gt v (1 / 8) with h | h
  · rw [radialBump_eq_zero_of_le (by norm_num) (by linarith)]; simp
  · have : 8 < v := by
      by_contra h'
      exact hv ⟨h.le, not_lt.1 h'⟩
    rw [radialBump_eq_zero_of_ge (by norm_num) (by linarith)]; simp

private theorem symBump_far {H B x : ℝ} (hH : 0 < H) (hB : 0 < B) (hx : 2 * H / B ≤ |x|) :
    symBump (B * x / H) = 0 := by
  apply symBump_eq_zero
  rw [abs_div, abs_mul, abs_of_pos hB, abs_of_pos hH, le_div_iff₀ hH]
  rw [div_le_iff₀ hB] at hx
  linarith

private theorem kern_eq_zero_of_far (W : Finset ℝ) {H B u v : ℝ} (hH : 0 < H) (hB : 0 < B)
    (h : 2 * H / B ≤ |u - v|) : kern W H B u v = 0 := by
  unfold kern
  rw [symBump_far hH hB h]; simp

private theorem smoothedExpSum_nonneg (W : Finset ℝ) (H B u : ℝ) : 0 ≤ smoothedExpSum W H B u :=
  Real.sqrt_nonneg _

private theorem smoothedExpSum_sq_eq_integral (W : Finset ℝ) {H B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    smoothedExpSum W H B u ^ 2 = ∫ v, kern W H B u v :=
  Real.sq_sqrt (integral_nonneg fun v => kern_nonneg W hB u v)

private theorem continuous_integral_kern (W : Finset ℝ) (H B : ℝ) :
    Continuous fun u => ∫ v, kern W H B u v := by
  have h : (fun u => ∫ v, kern W H B u v) = fun u => ∫ v in Set.Icc (1 / 8 : ℝ) 8,
      kern W H B u v := by
    funext u
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun v hv => kern_eq_zero_of_notMem W H B u hv).symm
  rw [h]
  exact continuous_parametric_integral_of_continuous (continuous_kern W H B) isCompact_Icc

private theorem continuous_smoothedExpSum (W : Finset ℝ) (H B : ℝ) :
    Continuous (smoothedExpSum W H B) :=
  Real.continuous_sqrt.comp (continuous_integral_kern W H B)

private theorem continuous_smoothedExpSum_sq (W : Finset ℝ) (H B : ℝ) :
    Continuous fun u => smoothedExpSum W H B u ^ 2 :=
  (continuous_smoothedExpSum W H B).pow 2

private theorem smoothedExpSum_eq_zero (W : Finset ℝ) {H B u : ℝ} (hH : 0 < H) (hB : 0 < B)
    (hu : u ∉ Set.Icc (1 / 8 - 2 * H / B) (8 + 2 * H / B)) : smoothedExpSum W H B u = 0 := by
  have h0 : ∀ v, kern W H B u v = 0 := by
    intro v
    by_cases hv : v ∈ Set.Icc (1 / 8 : ℝ) 8
    · apply kern_eq_zero_of_far W hH hB
      simp only [Set.mem_Icc, not_and_or, not_le] at hu
      obtain ⟨hv1, hv2⟩ := hv
      have : 0 < 2 * H / B := by positivity
      rcases hu with hu | hu
      · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    · exact kern_eq_zero_of_notMem W H B u hv
  have : (∫ v, kern W H B u v) = 0 := by simp [h0]
  change Real.sqrt (∫ v, kern W H B u v) = 0
  rw [this, Real.sqrt_zero]

private theorem integrable_symBump {H B : ℝ} (hH : 0 < H) (hB : 0 < B) (c : ℝ) :
    Integrable fun x => B * symBump (B * (x - c) / H) := by
  refine Continuous.integrable_of_hasCompactSupport (by
    exact continuous_const.mul (continuous_symBump.comp (by fun_prop))) ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := c - 2 * H / B) (b := c + 2 * H / B))
    fun x hx => ?_
  have : 2 * H / B ≤ |x - c| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    have : 0 < 2 * H / B := by positivity
    rcases hx with hx | hx
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [symBump_far hH hB this, mul_zero]

private theorem integral_symBump_le {H B : ℝ} (hH : 0 < H) (hB : 0 < B) (c : ℝ) :
    ∫ x, B * symBump (B * (x - c) / H) ≤ 4 * H := by
  set s := Set.Icc (c - 2 * H / B) (c + 2 * H / B)
  have hint : Integrable (s.indicator fun _ => B) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  calc ∫ x, B * symBump (B * (x - c) / H) ≤ ∫ x, s.indicator (fun _ => B) x := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) hint
          (Filter.Eventually.of_forall fun x => ?_)
        · have := symBump_nonneg (B * (x - c) / H)
          simp only [Pi.zero_apply]; positivity
        · by_cases hx : x ∈ s
          · rw [Set.indicator_of_mem hx]
            have := symBump_le_one (B * (x - c) / H)
            nlinarith
          · rw [Set.indicator_of_notMem hx]
            have : 2 * H / B ≤ |x - c| := by
              simp only [s, Set.mem_Icc, not_and_or, not_le] at hx
              have : 0 < 2 * H / B := by positivity
              rcases hx with hx | hx
              · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            change B * symBump (B * (x - c) / H) ≤ 0
            rw [symBump_far hH hB this, mul_zero]
    _ = 4 * H := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul]
        have : 0 < 2 * H / B := by positivity
        rw [max_eq_left (by linarith)]
        field_simp
        ring

private theorem smoothedExpSum_sq_le (W : Finset ℝ) {H B : ℝ} (hH : 0 < H) (hB : 0 < B)
    (u : ℝ) : smoothedExpSum W H B u ^ 2 ≤ 4 * H * (W.card : ℝ) ^ 2 := by
  rw [smoothedExpSum_sq_eq_integral W hB.le]
  have hsym : ∀ v, symBump (B * (u - v) / H) = symBump (B * (v - u) / H) := fun v => by
    rw [← symBump_neg]; ring_nf
  calc ∫ v, kern W H B u v ≤ ∫ v, B * symBump (B * (v - u) / H) * (W.card : ℝ) ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => ?_)
          ((integrable_symBump hH hB u).mul_const _) (Filter.Eventually.of_forall fun v => ?_)
        · exact kern_nonneg W hB.le u v
        · simp only [kern, hsym v]
          have h1 := symBump_nonneg (B * (v - u) / H)
          have h2 := radialBump_le_one (1 / 4) 4 v
          have h3 := radialBump_nonneg (1 / 4) 4 v
          have h4 := norm_expSum_le_card W v
          have h5 : ‖expSum W v‖ ^ 2 ≤ (W.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
          have h6 : radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2 ≤ (W.card : ℝ) ^ 2 :=
            (mul_le_of_le_one_left (by positivity) h2).trans h5
          calc B * symBump (B * (v - u) / H) * radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2
              = B * symBump (B * (v - u) / H) * (radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2) := by
                ring
            _ ≤ B * symBump (B * (v - u) / H) * (W.card : ℝ) ^ 2 := by
                gcongr
    _ = (∫ v, B * symBump (B * (v - u) / H)) * (W.card : ℝ) ^ 2 := integral_mul_const _ _
    _ ≤ 4 * H * (W.card : ℝ) ^ 2 := by
        gcongr
        exact integral_symBump_le hH hB u

private theorem hasCompactSupport_smoothedExpSum (W : Finset ℝ) {H B : ℝ} (hH : 0 < H)
    (hB : 0 < B) : HasCompactSupport (smoothedExpSum W H B) :=
  HasCompactSupport.intro isCompact_Icc fun _ hu => smoothedExpSum_eq_zero W hH hB hu

private theorem integrable_smoothedExpSum_pow (W : Finset ℝ) {H B : ℝ} (hH : 0 < H)
    (hB : 0 < B) (k : ℕ) (hk : k ≠ 0) : Integrable fun u => smoothedExpSum W H B u ^ k := by
  refine Continuous.integrable_of_hasCompactSupport ((continuous_smoothedExpSum W H B).pow k) ?_
  exact HasCompactSupport.intro isCompact_Icc fun u hu => by
    rw [smoothedExpSum_eq_zero W hH hB hu, zero_pow hk]

-- The function $\psi_{[1/4,4]}(v) |R(v)|^2$.
private theorem continuous_bump_expSum (W : Finset ℝ) :
    Continuous fun v => radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2 := by
  have : (fun v => radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2) =
      fun v => radialBump (1 / 4) 4 v * ‖expSum W (max v (1 / 16))‖ ^ 2 := by
    funext v
    rcases le_or_gt v (1 / 8) with hv | hv
    · rw [radialBump_eq_zero_of_le (by norm_num) (by linarith)]; simp
    · rw [max_eq_left (by linarith)]
  rw [this]
  exact (continuous_radialBump _ _).mul
    ((continuous_norm.comp (continuous_expSum_max W (by norm_num))).pow 2)

private theorem integral_smoothedExpSum_sq_le (W : Finset ℝ) {H B : ℝ} (hH : 0 < H)
    (hB : 0 < B) : ∫ u, smoothedExpSum W H B u ^ 2 ≤
      4 * H * ∫ v in (8 : ℝ)⁻¹..8, ‖expSum W v‖ ^ 2 := by
  set g : ℝ → ℝ := fun v => radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2 with hg
  have hgnn : ∀ v, 0 ≤ g v := fun v => mul_nonneg (radialBump_nonneg _ _ _) (by positivity)
  have hg0 : ∀ v ∉ Set.Icc (1 / 8 : ℝ) 8, g v = 0 := by
    intro v hv
    rcases le_or_gt v (1 / 8) with h | h
    · simp only [g, radialBump_eq_zero_of_le (by norm_num : (0 : ℝ) < 1 / 4)
        (by linarith : v ≤ 1 / 4 / 2), zero_mul]
    · have : 8 < v := by
        by_contra h'
        exact hv ⟨h.le, not_lt.1 h'⟩
      simp only [g, radialBump_eq_zero_of_ge (by norm_num : (0 : ℝ) < 4)
        (by linarith : 2 * 4 ≤ v), zero_mul]
  have hgint : Integrable g := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_bump_expSum W) ?_
    exact HasCompactSupport.intro isCompact_Icc hg0
  -- integrability of the kernel on the plane
  have hK : Integrable (Function.uncurry (kern W H B)) (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_kern W H B) ?_
    refine HasCompactSupport.intro ((isCompact_Icc (a := 1 / 8 - 2 * H / B)
      (b := 8 + 2 * H / B)).prod (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 8))) fun p hp => ?_
    change kern W H B p.1 p.2 = 0
    by_cases hv : p.2 ∈ Set.Icc (1 / 8 : ℝ) 8
    · have hu : p.1 ∉ Set.Icc (1 / 8 - 2 * H / B) (8 + 2 * H / B) := fun hu =>
        hp (Set.mk_mem_prod hu hv)
      apply kern_eq_zero_of_far W hH hB
      simp only [Set.mem_Icc, not_and_or, not_le] at hu
      obtain ⟨hv1, hv2⟩ := hv
      have : 0 < 2 * H / B := by positivity
      rcases hu with hu | hu
      · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    · exact kern_eq_zero_of_notMem W H B p.1 hv
  calc ∫ u, smoothedExpSum W H B u ^ 2 = ∫ u, ∫ v, kern W H B u v :=
        integral_congr_ae (Filter.Eventually.of_forall fun u =>
          smoothedExpSum_sq_eq_integral W hB.le u)
    _ = ∫ v, ∫ u, kern W H B u v := integral_integral_swap hK
    _ ≤ ∫ v, 4 * H * g v := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => ?_)
          (hgint.const_mul _) (Filter.Eventually.of_forall fun v => ?_)
        · exact integral_nonneg fun u => kern_nonneg W hB.le u v
        · have : (fun u => kern W H B u v) = fun u => B * symBump (B * (u - v) / H) * g v := by
            funext u; simp only [kern, g]; ring
          simp only [this]
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right (integral_symBump_le hH hB v) (hgnn v)
    _ = 4 * H * ∫ v, g v := integral_const_mul _ _
    _ ≤ 4 * H * ∫ v in (8 : ℝ)⁻¹..8, ‖expSum W v‖ ^ 2 := by
        gcongr
        rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero hg0]
        have hc : ContinuousOn (fun v => ‖expSum W v‖ ^ 2) (Set.Icc (1 / 8 : ℝ) 8) :=
          ((continuousOn_expSum W (show (0 : ℝ) < 1 / 8 by norm_num)).mono
            Set.Icc_subset_Ici_self).norm.pow 2
        rw [show ((8 : ℝ)⁻¹) = 1 / 8 by norm_num]
        refine setIntegral_mono_on (hgint.integrableOn) hc.integrableOn_Icc measurableSet_Icc
          fun v _ => ?_
        exact mul_le_of_le_one_left (by positivity) (radialBump_le_one _ _ _)

/-! ### Covering sums over annuli by sums over dyadic ranges -/

-- The sum inside the integral defining sums of affine images.
private def affSum (f : ℝ → ℝ) (M₁ M₂ M₃ : ℕ) (u : ℝ) : ℝ :=
  ∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
    ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₃ ∈ Finset.Icc (-(M₃ : ℤ)) M₃,
      f ((m₁ * u + m₃) / m₂)

private theorem affineIntegral_eq (f : ℝ → ℝ) (M₁ M₂ M₃ : ℕ) :
    affineIntegral f M₁ M₂ M₃ = ∫ u, affSum f M₁ M₂ M₃ u ^ 2 := rfl

private theorem sum_comp_le {α β : Type*} (s : Finset α) (e : α → β)
    (he : Set.InjOn e s) (φ : β → ℝ) (hφ : ∀ y, 0 ≤ φ y) (r : ℕ) (D : ℕ → Finset β)
    (hD : ∀ x ∈ s, ∃ i < r, e x ∈ D i) :
    ∑ x ∈ s, φ (e x) ≤ ∑ i ∈ Finset.range r, ∑ y ∈ D i, φ y := by
  classical
  rw [← Finset.sum_image he]
  calc ∑ y ∈ s.image e, φ y
      ≤ ∑ y ∈ s.image e, ∑ i ∈ Finset.range r, if y ∈ D i then φ y else 0 := by
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨i, hi, hiD⟩ := hD x hx
        have := Finset.single_le_sum (f := fun j => if e x ∈ D j then φ (e x) else 0)
          (fun j _ => by split_ifs <;> simp [hφ]) (Finset.mem_range.2 hi)
        simpa [hiD] using this
    _ = ∑ i ∈ Finset.range r, ∑ y ∈ s.image e, if y ∈ D i then φ y else 0 := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range r, ∑ y ∈ D i, φ y := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => (Finset.mem_filter.1 hy).2)
          fun y _ _ => hφ y

private theorem exists_dyadic {L x : ℕ} (r : ℕ) (hL : L < x) (hx : x ≤ 2 ^ r * L) :
    ∃ i < r, 2 ^ i * L < x ∧ x ≤ 2 * (2 ^ i * L) := by
  induction r with
  | zero => simp at hx; omega
  | succ r ih =>
    by_cases h : x ≤ 2 ^ r * L
    · obtain ⟨i, hi, h1⟩ := ih h
      exact ⟨i, by omega, h1⟩
    · refine ⟨r, by omega, by omega, ?_⟩
      rw [pow_succ] at hx
      linarith

-- One sign class of the middle index: the terms are rewritten with the indices multiplied by
-- $2\sigma$, which makes the middle index a positive natural number and every index even.
private theorem sum_affine_signed_le (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (S₁ S₂ S₃ : Finset ℤ)
    (L₁ L₂ K : ℕ) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (h₁ : ∀ m ∈ S₁, (L₁ : ℤ) ≤ |m| ∧ |m| ≤ 64 * L₁)
    (h₂ : ∀ m ∈ S₂, (L₂ : ℤ) ≤ |m| ∧ |m| ≤ 64 * L₂) (h₃ : ∀ m ∈ S₃, |m| ≤ K)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hpos : ∀ m ∈ S₂, 0 < σ * m) (u : ℝ) :
    ∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂) ≤
      ∑ i ∈ Finset.range 7, ∑ k ∈ Finset.range 7, affSum f (2 ^ i * L₁) (2 ^ k * L₂) (2 * K) u := by
  set F : ℤ → ℕ → ℤ → ℝ := fun n₁ n₂ n₃ => f ((n₁ * u + n₃) / n₂) with hF
  have hFnn : ∀ n₁ n₂ n₃, 0 ≤ F n₁ n₂ n₃ := fun _ _ _ => hf _
  have hσR : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have key : ∀ m₁ m₂ m₃ : ℤ, m₂ ∈ S₂ →
      f ((m₁ * u + m₃) / m₂) = F (2 * σ * m₁) (2 * σ * m₂).toNat (2 * σ * m₃) := by
    intro m₁ m₂ m₃ hm₂
    have hp := hpos m₂ hm₂
    have hm₂R : (m₂ : ℝ) ≠ 0 := by
      have : m₂ ≠ 0 := by rintro rfl; simp at hp
      exact_mod_cast this
    have hcast : (((2 * σ * m₂).toNat : ℕ) : ℝ) = 2 * σ * m₂ := by
      have : (((2 * σ * m₂).toNat : ℕ) : ℤ) = 2 * σ * m₂ :=
        Int.toNat_of_nonneg (by rcases hσ with rfl | rfl <;> omega)
      exact_mod_cast this
    simp only [hF, hcast]
    congr 1
    push_cast
    field_simp
  -- the innermost index
  have step3 : ∀ (n₁ : ℤ) (n₂ : ℕ), ∑ m₃ ∈ S₃, F n₁ n₂ (2 * σ * m₃) ≤
      ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ), F n₁ n₂ n₃ := by
    intro n₁ n₂
    have hinj : Set.InjOn (fun m : ℤ => 2 * σ * m) S₃ := fun a _ b _ hab => by
      rcases hσ with rfl | rfl <;> simp only at hab <;> omega
    rw [← Finset.sum_image (f := F n₁ n₂) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => hFnn _ _ _
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hy
    have := h₃ m hm
    rw [abs_le] at this
    rw [Finset.mem_Icc]
    push_cast
    rcases hσ with rfl | rfl <;> constructor <;> omega
  -- the middle index
  have step2 : ∀ n₁ : ℤ, ∑ m₂ ∈ S₂, ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
      F n₁ (2 * σ * m₂).toNat n₃ ≤ ∑ k ∈ Finset.range 7, ∑ n₂ ∈ Finset.Ioc (2 ^ k * L₂)
        (2 * (2 ^ k * L₂)), ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          F n₁ n₂ n₃ := by
    intro n₁
    refine sum_comp_le S₂ (fun m => (2 * σ * m).toNat) (fun a ha b hb hab => ?_)
      (fun n₂ => ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ), F n₁ n₂ n₃)
      (fun _ => Finset.sum_nonneg fun _ _ => hFnn _ _ _) 7
      (fun k => Finset.Ioc (2 ^ k * L₂) (2 * (2 ^ k * L₂))) fun m hm => ?_
    · have := hpos a ha
      have := hpos b hb
      simp only at hab
      rcases hσ with rfl | rfl <;> omega
    · have hp := hpos m hm
      obtain ⟨hm1, hm2⟩ := h₂ m hm
      rw [Int.abs_eq_natAbs] at hm1 hm2
      have hx : (2 * σ * m).toNat = 2 * m.natAbs := by rcases hσ with rfl | rfl <;> omega
      obtain ⟨i, hi, hi1, hi2⟩ := exists_dyadic (L := L₂) (x := 2 * m.natAbs) 7 (by omega)
        (by norm_num; omega)
      exact ⟨i, hi, by rw [hx, Finset.mem_Ioc]; exact ⟨hi1, hi2⟩⟩
  -- the outer index
  have step1 : ∑ m₁ ∈ S₁, ∑ k ∈ Finset.range 7, ∑ n₂ ∈ Finset.Ioc (2 ^ k * L₂)
        (2 * (2 ^ k * L₂)), ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          F (2 * σ * m₁) n₂ n₃ ≤
      ∑ i ∈ Finset.range 7, ∑ n₁ ∈ (Finset.Icc (-(2 * ((2 ^ i * L₁ : ℕ) : ℤ)))
        (2 * ((2 ^ i * L₁ : ℕ) : ℤ))).filter (fun m => ((2 ^ i * L₁ : ℕ) : ℤ) < |m|),
        ∑ k ∈ Finset.range 7, ∑ n₂ ∈ Finset.Ioc (2 ^ k * L₂) (2 * (2 ^ k * L₂)),
          ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ), F n₁ n₂ n₃ := by
    refine sum_comp_le S₁ (fun m => 2 * σ * m) (fun a _ b _ hab => ?_)
      (fun n₁ => ∑ k ∈ Finset.range 7, ∑ n₂ ∈ Finset.Ioc (2 ^ k * L₂) (2 * (2 ^ k * L₂)),
          ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ), F n₁ n₂ n₃)
      (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hFnn _ _ _) 7
      (fun i => (Finset.Icc (-(2 * ((2 ^ i * L₁ : ℕ) : ℤ)))
        (2 * ((2 ^ i * L₁ : ℕ) : ℤ))).filter (fun m => ((2 ^ i * L₁ : ℕ) : ℤ) < |m|))
      fun m hm => ?_
    · simp only at hab
      rcases hσ with rfl | rfl <;> omega
    · obtain ⟨hm1, hm2⟩ := h₁ m hm
      rw [Int.abs_eq_natAbs] at hm1 hm2
      have hx : (2 * σ * m).natAbs = 2 * m.natAbs := by rcases hσ with rfl | rfl <;> omega
      obtain ⟨i, hi, hi1, hi2⟩ := exists_dyadic (L := L₁) (x := 2 * m.natAbs) 7 (by omega)
        (by norm_num; omega)
      refine ⟨i, hi, ?_⟩
      rw [← hx] at hi1 hi2
      generalize 2 ^ i * L₁ = P at hi1 hi2 ⊢
      rw [Finset.mem_filter, Finset.mem_Icc, Int.abs_eq_natAbs]
      omega
  have e1 : ∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂) =
      ∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, F (2 * σ * m₁) (2 * σ * m₂).toNat (2 * σ * m₃) :=
    Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ hm₂ =>
      Finset.sum_congr rfl fun m₃ _ => key m₁ m₂ m₃ hm₂
  have e2 : ∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, F (2 * σ * m₁) (2 * σ * m₂).toNat (2 * σ * m₃) ≤
      ∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
        F (2 * σ * m₁) (2 * σ * m₂).toNat n₃ :=
    Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ =>
      step3 (2 * σ * m₁) (2 * σ * m₂).toNat
  have e3 : ∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
        F (2 * σ * m₁) (2 * σ * m₂).toNat n₃ ≤
      ∑ m₁ ∈ S₁, ∑ k ∈ Finset.range 7, ∑ n₂ ∈ Finset.Ioc (2 ^ k * L₂)
        (2 * (2 ^ k * L₂)), ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          F (2 * σ * m₁) n₂ n₃ :=
    Finset.sum_le_sum fun m₁ _ => step2 (2 * σ * m₁)
  have e4 : ∑ i ∈ Finset.range 7, ∑ n₁ ∈ (Finset.Icc (-(2 * ((2 ^ i * L₁ : ℕ) : ℤ)))
        (2 * ((2 ^ i * L₁ : ℕ) : ℤ))).filter (fun m => ((2 ^ i * L₁ : ℕ) : ℤ) < |m|),
        ∑ k ∈ Finset.range 7, ∑ n₂ ∈ Finset.Ioc (2 ^ k * L₂) (2 * (2 ^ k * L₂)),
          ∑ n₃ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ), F n₁ n₂ n₃ =
      ∑ i ∈ Finset.range 7, ∑ k ∈ Finset.range 7,
        affSum f (2 ^ i * L₁) (2 ^ k * L₂) (2 * K) u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rfl
  rw [e1, ← e4]
  exact e2.trans (e3.trans step1)

-- Covering. Sums of $f \ge 0$ at $\frac{m_1 u + m_3}{m_2}$ over $L_1 \le |m_1| \le 64 L_1$,
-- $L_2 \le |m_2| \le 64 L_2$, $|m_3| \le K$ are at most twice the sum of $49$ sums over dyadic
-- ranges.
private theorem sum_affine_le (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (S₁ S₂ S₃ : Finset ℤ)
    (L₁ L₂ K : ℕ) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (h₁ : ∀ m ∈ S₁, (L₁ : ℤ) ≤ |m| ∧ |m| ≤ 64 * L₁)
    (h₂ : ∀ m ∈ S₂, (L₂ : ℤ) ≤ |m| ∧ |m| ≤ 64 * L₂) (h₃ : ∀ m ∈ S₃, |m| ≤ K) (u : ℝ) :
    ∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂) ≤
      2 * ∑ i ∈ Finset.range 7, ∑ k ∈ Finset.range 7,
        affSum f (2 ^ i * L₁) (2 ^ k * L₂) (2 * K) u := by
  have hsplit : ∀ m₁ : ℤ, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂) =
      ∑ m₂ ∈ S₂.filter (fun m => 0 < m), ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂) +
      ∑ m₂ ∈ S₂.filter (fun m => ¬ 0 < m), ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂) := fun m₁ =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp only [hsplit, Finset.sum_add_distrib]
  have hA := sum_affine_signed_le f hf S₁ (S₂.filter fun m => 0 < m) S₃ L₁ L₂ K hL₁ hL₂ h₁
    (fun m hm => h₂ m (Finset.mem_filter.1 hm).1) h₃ 1 (Or.inl rfl)
    (fun m hm => by simpa using (Finset.mem_filter.1 hm).2) u
  have hB := sum_affine_signed_le f hf S₁ (S₂.filter fun m => ¬ 0 < m) S₃ L₁ L₂ K hL₁ hL₂ h₁
    (fun m hm => h₂ m (Finset.mem_filter.1 hm).1) h₃ (-1) (Or.inr rfl)
    (fun m hm => by
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
      have := (h₂ m hm1).1
      rw [Int.abs_eq_natAbs] at this
      omega) u
  linarith

private theorem continuous_affSum {f : ℝ → ℝ} (hf : Continuous f) (M₁ M₂ M₃ : ℕ) :
    Continuous (affSum f M₁ M₂ M₃) := by
  unfold affSum
  exact continuous_finsetSum _ fun m₁ _ => continuous_finsetSum _ fun m₂ _ =>
    continuous_finsetSum _ fun m₃ _ => hf.comp (by fun_prop)

private theorem integrable_affSum_sq {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (hfs : ∀ x, f x ≠ 0 → |x| ≤ c) (M₁ M₂ M₃ : ℕ) :
    Integrable fun u => affSum f M₁ M₂ M₃ u ^ 2 := by
  refine Continuous.integrable_of_hasCompactSupport ((continuous_affSum hf _ _ _).pow 2) ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * |c| * M₂ + M₃))
    (b := 2 * |c| * M₂ + M₃)) fun u hu => ?_
  have hu' : 2 * |c| * M₂ + M₃ < |u| := by
    by_contra h
    exact hu (abs_le.1 (not_lt.1 h))
  have h0 : affSum f M₁ M₂ M₃ u = 0 := by
    unfold affSum
    refine Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ =>
      Finset.sum_eq_zero fun m₃ hm₃ => ?_
    by_contra hne
    have hx := hfs _ hne
    rw [Finset.mem_filter] at hm₁
    rw [Finset.mem_Ioc] at hm₂
    rw [Finset.mem_Icc] at hm₃
    have h1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
      have : (1 : ℤ) ≤ |m₁| := by omega
      rw [← Int.cast_abs]; exact_mod_cast this
    have h2 : (1 : ℝ) ≤ m₂ := by exact_mod_cast (by omega : 1 ≤ m₂)
    have h2' : (m₂ : ℝ) ≤ 2 * M₂ := by exact_mod_cast hm₂.2
    have h3 : |(m₃ : ℝ)| ≤ M₃ := by
      rw [abs_le]; constructor <;> [exact_mod_cast (by omega : -(M₃ : ℤ) ≤ m₃);
        exact_mod_cast hm₃.2]
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < m₂), div_le_iff₀ (by linarith)] at hx
    have hc : 0 ≤ c := (abs_nonneg _).trans (hfs _ hne)
    have hcc : c ≤ |c| := le_abs_self c
    have : |(m₁ : ℝ) * u| ≤ |(m₁ : ℝ) * u + m₃| + |(m₃ : ℝ)| := by
      have := abs_add_le ((m₁ : ℝ) * u + m₃) (-(m₃ : ℝ))
      rw [abs_neg, add_neg_cancel_right] at this
      exact this
    rw [abs_mul] at this
    have : |u| ≤ |(m₁ : ℝ)| * |u| := le_mul_of_one_le_left (abs_nonneg _) h1
    nlinarith
  rw [h0]; norm_num

private theorem integral_affSum_sq_le {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (hfs : ∀ x, f x ≠ 0 → |x| ≤ c) (M₁ M₂ M₃ : ℕ) :
    ∫ u in (1 / 2 : ℝ)..2, affSum f M₁ M₂ M₃ u ^ 2 ≤ affineIntegral f M₁ M₂ M₃ := by
  rw [intervalIntegral.integral_of_le (by norm_num), affineIntegral_eq]
  exact setIntegral_le_integral (integrable_affSum_sq hf hfs M₁ M₂ M₃)
    (Filter.Eventually.of_forall fun u => sq_nonneg _)

-- Squared sums of affine images over $[1/2, 2]$. Proposition 9.1 applied to each of the
-- $49$ dyadic pieces of the covering.
private theorem integral_sq_sum_affine_le (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hfc : Continuous f) {c : ℝ} (hfs : ∀ x, f x ≠ 0 → |x| ≤ c) (S₁ S₂ S₃ : Finset ℤ)
    (L₁ L₂ K M' : ℕ) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (h₁ : ∀ m ∈ S₁, (L₁ : ℤ) ≤ |m| ∧ |m| ≤ 64 * L₁)
    (h₂ : ∀ m ∈ S₂, (L₂ : ℤ) ≤ |m| ∧ |m| ≤ 64 * L₂) (h₃ : ∀ m ∈ S₃, |m| ≤ K)
    (hM₁ : 64 * L₁ ≤ M') (hM₂ : 64 * L₂ ≤ M') (hM₃ : 2 * K ≤ M') {Λ : ℝ}
    (hΛ : ∀ K₁ K₂ K₃ : ℕ, K₁ ≤ M' → K₂ ≤ M' → K₃ ≤ M' → affineIntegral f K₁ K₂ K₃ ≤ Λ) :
    ∫ u in (1 / 2 : ℝ)..2, (∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂)) ^ 2 ≤
      9604 * Λ := by
  set a : ℕ × ℕ → ℝ → ℝ := fun ik u => affSum f (2 ^ ik.1 * L₁) (2 ^ ik.2 * L₂) (2 * K) u
    with ha
  set J := Finset.range 7 ×ˢ Finset.range 7 with hJ
  have hpt : ∀ u, (∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂)) ^ 2 ≤
      196 * ∑ ik ∈ J, a ik u ^ 2 := by
    intro u
    have hcov := sum_affine_le f hf0 S₁ S₂ S₃ L₁ L₂ K hL₁ hL₂ h₁ h₂ h₃ u
    have hJsum : ∑ ik ∈ J, a ik u = ∑ i ∈ Finset.range 7, ∑ k ∈ Finset.range 7,
        affSum f (2 ^ i * L₁) (2 ^ k * L₂) (2 * K) u := by
      rw [hJ, Finset.sum_product]
    rw [← hJsum] at hcov
    have hnn : 0 ≤ ∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        hf0 _
    have hcs := sq_sum_le_card_mul_sum_sq (s := J) (f := fun ik => a ik u)
    have hcard : (J.card : ℝ) = 49 := by simp [hJ]
    rw [hcard] at hcs
    calc (∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂)) ^ 2
        ≤ (2 * ∑ ik ∈ J, a ik u) ^ 2 := pow_le_pow_left₀ hnn hcov 2
      _ = 4 * (∑ ik ∈ J, a ik u) ^ 2 := by ring
      _ ≤ 4 * (49 * ∑ ik ∈ J, a ik u ^ 2) := by gcongr
      _ = 196 * ∑ ik ∈ J, a ik u ^ 2 := by ring
  have hcontL : Continuous fun u =>
      (∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂)) ^ 2 :=
    (continuous_finsetSum _ fun m₁ _ => continuous_finsetSum _ fun m₂ _ =>
      continuous_finsetSum _ fun m₃ _ => hfc.comp (by fun_prop)).pow 2
  have hcont : ∀ ik, Continuous fun u => a ik u ^ 2 := fun ik =>
    (continuous_affSum hfc _ _ _).pow 2
  calc ∫ u in (1 / 2 : ℝ)..2, (∑ m₁ ∈ S₁, ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, f ((m₁ * u + m₃) / m₂)) ^ 2
      ≤ ∫ u in (1 / 2 : ℝ)..2, 196 * ∑ ik ∈ J, a ik u ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num) (hcontL.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_finsetSum _ fun ik _ => hcont ik)).intervalIntegrable
            _ _) fun u _ => hpt u
    _ = 196 * ∑ ik ∈ J, ∫ u in (1 / 2 : ℝ)..2, a ik u ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun ik _ => (hcont ik).intervalIntegrable _ _]
    _ ≤ 196 * ∑ _ik ∈ J, Λ := by
        gcongr with ik hik
        refine (integral_affSum_sq_le hfc hfs _ _ _).trans (hΛ _ _ _ ?_ ?_ ?_)
        · rw [hJ, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hik
          calc 2 ^ ik.1 * L₁ ≤ 2 ^ 6 * L₁ :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
            _ ≤ M' := by omega
        · rw [hJ, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hik
          calc 2 ^ ik.2 * L₂ ≤ 2 ^ 6 * L₂ :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
            _ ≤ M' := by omega
        · exact hM₃
    _ = 9604 * Λ := by simp [hJ]; ring

/-! ### Cauchy–Schwarz and a change of variables -/

private theorem integral_mul_le_sqrt {p q : ℝ → ℝ} {a b X Y : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Set.Icc a b)) (hq : ContinuousOn q (Set.Icc a b))
    (hX : ∫ x in a..b, p x ^ 2 ≤ X) (hY : ∫ x in a..b, q x ^ 2 ≤ Y) (hX0 : 0 < X) (hY0 : 0 < Y) :
    ∫ x in a..b, p x * q x ≤ Real.sqrt (X * Y) := by
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hp2 : IntervalIntegrable (fun x => p x ^ 2) volume a b :=
    (hp.pow 2).intervalIntegrable_of_Icc hab
  have hq2 : IntervalIntegrable (fun x => q x ^ 2) volume a b :=
    (hq.pow 2).intervalIntegrable_of_Icc hab
  have hpq : IntervalIntegrable (fun x => p x * q x) volume a b :=
    (hp.mul hq).intervalIntegrable_of_Icc hab
  set l := Real.sqrt Y / Real.sqrt X with hl
  have hsX := Real.sqrt_pos.2 hX0
  have hsY := Real.sqrt_pos.2 hY0
  have hl0 : 0 < l := div_pos hsY hsX
  have hpt : ∀ x, p x * q x ≤ l / 2 * p x ^ 2 + 1 / (2 * l) * q x ^ 2 := by
    intro x
    have h := sq_nonneg (l * p x - q x)
    have : l / 2 * p x ^ 2 + 1 / (2 * l) * q x ^ 2 - p x * q x = (l * p x - q x) ^ 2 / (2 * l) := by
      field_simp; ring
    have : 0 ≤ (l * p x - q x) ^ 2 / (2 * l) := by positivity
    linarith
  calc ∫ x in a..b, p x * q x ≤ ∫ x in a..b, (l / 2 * p x ^ 2 + 1 / (2 * l) * q x ^ 2) :=
        intervalIntegral.integral_mono_on hab hpq ((hp2.const_mul _).add (hq2.const_mul _))
          fun x _ => hpt x
    _ = l / 2 * (∫ x in a..b, p x ^ 2) + 1 / (2 * l) * ∫ x in a..b, q x ^ 2 := by
        rw [intervalIntegral.integral_add (hp2.const_mul _) (hq2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ l / 2 * X + 1 / (2 * l) * Y :=
        add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
          (mul_le_mul_of_nonneg_left hY (by positivity))
    _ = Real.sqrt (X * Y) := by
        rw [Real.sqrt_mul hX0.le]
        have hX' : X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX0.le).symm
        have hY' : Y = Real.sqrt Y ^ 2 := (Real.sq_sqrt hY0.le).symm
        set sX := Real.sqrt X
        set sY := Real.sqrt Y
        rw [hl, hX', hY']
        field_simp
        ring

-- Inversion. For $h \ge 0$ continuous on $[1/2, 2]$,
-- $\int_{1/2}^2 h(1/v)\, dv \le 4 \int_{1/2}^2 h(u)\, du$.
private theorem integral_comp_inv_le {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc (1 / 2) 2))
    (h0 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, 0 ≤ h x) :
    ∫ v in (1 / 2 : ℝ)..2, h v⁻¹ ≤ 4 * ∫ u in (1 / 2 : ℝ)..2, h u := by
  have hmaps : Set.MapsTo (fun v : ℝ => v⁻¹) (Set.Icc (1 / 2) 2) (Set.Icc (1 / 2) 2) := by
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    have hv0 : 0 < v := by linarith
    constructor
    · rw [le_inv_comm₀ (by norm_num) hv0]; linarith
    · rw [inv_le_comm₀ hv0 (by norm_num)]; linarith
  have hinv : ContinuousOn (fun v : ℝ => v⁻¹) (Set.Icc (1 / 2) 2) :=
    continuousOn_inv₀.mono fun v hv => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (by linarith [hv.1] : (0 : ℝ) < v).ne'
  have hcomp : ContinuousOn (fun v => h v⁻¹) (Set.Icc (1 / 2) 2) := hc.comp hinv hmaps
  have hd : ContinuousOn (fun v : ℝ => -(v ^ 2)⁻¹) (Set.Icc (1 / 2) 2) :=
    ((continuousOn_inv₀.comp (continuous_pow 2).continuousOn fun v hv => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact pow_ne_zero 2 (by linarith [hv.1] : (0 : ℝ) < v).ne')).neg
  have hsub : ∫ v in (1 / 2 : ℝ)..2, h v⁻¹ * -(v ^ 2)⁻¹ = -∫ u in (1 / 2 : ℝ)..2, h u := by
    have := intervalIntegral.integral_comp_mul_deriv' (a := 1 / 2) (b := 2)
      (f := fun v : ℝ => v⁻¹) (f' := fun v => -(v ^ 2)⁻¹) (g := h)
      (fun v hv => hasDerivAt_inv (by
        rw [Set.uIcc_of_le (by norm_num)] at hv; linarith [hv.1]))
      (by rw [Set.uIcc_of_le (by norm_num)]; exact hd)
      (hc.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact hmaps.image_subset))
    simp only [Function.comp_def] at this
    rw [this, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
      intervalIntegral.integral_symm]
  have hpos : ∫ v in (1 / 2 : ℝ)..2, h v⁻¹ * (v ^ 2)⁻¹ = ∫ u in (1 / 2 : ℝ)..2, h u := by
    have : ∫ v in (1 / 2 : ℝ)..2, h v⁻¹ * -(v ^ 2)⁻¹ =
        -∫ v in (1 / 2 : ℝ)..2, h v⁻¹ * (v ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_neg]
      congr 1; funext v; ring
    linarith
  calc ∫ v in (1 / 2 : ℝ)..2, h v⁻¹ ≤ ∫ v in (1 / 2 : ℝ)..2, 4 * (h v⁻¹ * (v ^ 2)⁻¹) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hcomp.intervalIntegrable_of_Icc (by norm_num))
          (ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
            (continuousOn_const.mul (hcomp.mul (hd.neg.congr fun v _ => by simp)))) fun v hv => ?_
        have hv0 : 0 < v := by linarith [hv.1]
        have hhv := h0 _ (hmaps hv)
        have : v ^ 2 ≤ 4 := by nlinarith [hv.2]
        have : 1 ≤ 4 * (v ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
        nlinarith
    _ = 4 * ∫ u in (1 / 2 : ℝ)..2, h u := by rw [intervalIntegral.integral_const_mul, hpos]

/-! ### The two applications of Cauchy–Schwarz -/

-- Cauchy–Schwarz twice. If $\int_{1/2}^2 |R|^2 \le X$ and the fourth moments over
-- $[1/2, 2]$ of the sums of $\tilde R^2$ at both families of arguments are at most $K$, then
-- $\sum_m \tilde I_m \le (XK)^{1/2}$.
private theorem sum_tripleIntegral_le (W : Finset ℝ) (H B : ℝ) (I : Finset (ℤ × ℤ × ℤ))
    (hI : ∀ m ∈ I, m.2.1 ≠ 0) {X K : ℝ} (hX0 : 0 < X) (hK0 : 0 < K)
    (hX : ∫ v in (1 / 2 : ℝ)..2, ‖expSum W v‖ ^ 2 ≤ X)
    (hP : ∫ v in (1 / 2 : ℝ)..2,
      (∑ m ∈ I, smoothedExpSum W H B ((m.1 * v + m.2.2) / (m.2.1 * v)) ^ 2) ^ 2 ≤ K)
    (hQ : ∫ v in (1 / 2 : ℝ)..2,
      (∑ m ∈ I, smoothedExpSum W H B ((m.1 * v + m.2.2) / m.2.1) ^ 2) ^ 2 ≤ K) :
    ∑ m ∈ I, smoothedTripleIntegral W H B m.1 m.2.1 m.2.2 ≤ Real.sqrt (X * K) := by
  have hRt := continuous_smoothedExpSum W H B
  have ca : ∀ m ∈ I, ContinuousOn
      (fun v : ℝ => smoothedExpSum W H B ((m.1 * v + m.2.2) / (m.2.1 * v))) (Set.Icc (1 / 2) 2) :=
    fun m hm => hRt.comp_continuousOn ((by fun_prop : Continuous fun v : ℝ =>
      (m.1 : ℝ) * v + m.2.2).continuousOn.div (by fun_prop : Continuous fun v : ℝ =>
        (m.2.1 : ℝ) * v).continuousOn fun v hv =>
          mul_ne_zero (Int.cast_ne_zero.2 (hI m hm)) (by linarith [hv.1] : (0 : ℝ) < v).ne')
  have cb : ∀ m ∈ I, ContinuousOn
      (fun v : ℝ => smoothedExpSum W H B ((m.1 * v + m.2.2) / m.2.1)) (Set.Icc (1 / 2) 2) :=
    fun m _ => (hRt.comp (by fun_prop)).continuousOn
  have cR : ContinuousOn (fun v => ‖expSum W v‖) (Set.Icc (1 / 2 : ℝ) 2) :=
    ((continuousOn_expSum W (by norm_num : (0 : ℝ) < 1 / 2)).mono Set.Icc_subset_Ici_self).norm
  have cG : ContinuousOn (fun v : ℝ => ∑ m ∈ I,
      smoothedExpSum W H B ((m.1 * v + m.2.2) / (m.2.1 * v)) *
        smoothedExpSum W H B ((m.1 * v + m.2.2) / m.2.1)) (Set.Icc (1 / 2) 2) :=
    continuousOn_finsetSum _ fun m hm => (ca m hm).mul (cb m hm)
  have cP : ContinuousOn (fun v : ℝ => ∑ m ∈ I,
      smoothedExpSum W H B ((m.1 * v + m.2.2) / (m.2.1 * v)) ^ 2) (Set.Icc (1 / 2) 2) :=
    continuousOn_finsetSum _ fun m hm => (ca m hm).pow 2
  have cQ : ContinuousOn (fun v : ℝ => ∑ m ∈ I,
      smoothedExpSum W H B ((m.1 * v + m.2.2) / m.2.1) ^ 2) (Set.Icc (1 / 2) 2) :=
    continuousOn_finsetSum _ fun m hm => (cb m hm).pow 2
  have e1 : ∑ m ∈ I, smoothedTripleIntegral W H B m.1 m.2.1 m.2.2 =
      ∫ v in (1 / 2 : ℝ)..2, ‖expSum W v‖ * ∑ m ∈ I,
        smoothedExpSum W H B ((m.1 * v + m.2.2) / (m.2.1 * v)) *
          smoothedExpSum W H B ((m.1 * v + m.2.2) / m.2.1) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [intervalIntegral.integral_finsetSum (f := fun (m : ℤ × ℤ × ℤ) (v : ℝ) =>
      ‖expSum W v‖ * smoothedExpSum W H B ((m.1 * v + m.2.2) / (m.2.1 * v)) *
        smoothedExpSum W H B ((m.1 * v + m.2.2) / m.2.1)) fun m hm =>
      ((cR.mul (ca m hm)).mul (cb m hm)).intervalIntegrable_of_Icc (by norm_num)]
    rfl
  have hG : ∫ v in (1 / 2 : ℝ)..2, (∑ m ∈ I,
      smoothedExpSum W H B ((m.1 * v + m.2.2) / (m.2.1 * v)) *
        smoothedExpSum W H B ((m.1 * v + m.2.2) / m.2.1)) ^ 2 ≤ K := by
    have hPQ := integral_mul_le_sqrt (by norm_num) cP cQ hP hQ hK0 hK0
    rw [Real.sqrt_mul_self hK0.le] at hPQ
    refine le_trans (intervalIntegral.integral_mono_on (by norm_num)
      ((cG.pow 2).intervalIntegrable_of_Icc (by norm_num))
      ((cP.mul cQ).intervalIntegrable_of_Icc (by norm_num)) fun v _ => ?_) hPQ
    exact Finset.sum_mul_sq_le_sq_mul_sq I _ _
  rw [e1]
  exact integral_mul_le_sqrt (by norm_num) cR cG hX hG hX0 hK0

/-! ### Crude bounds -/

private theorem card_intAnnulus_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ((intAnnulus a b).card : ℝ) ≤ 2 * b + 3 := by
  have h1 : (intAnnulus a b).card ≤ (Finset.Icc (-⌈b⌉) ⌈b⌉).card := Finset.card_filter_le _ _
  have hc : 0 ≤ ⌈b⌉ := Int.ceil_nonneg hb
  have h2 : ((Finset.Icc (-⌈b⌉) ⌈b⌉).card : ℤ) = 2 * ⌈b⌉ + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have h3 : ((⌈b⌉ : ℤ) : ℝ) < b + 1 := Int.ceil_lt_add_one b
  have h4 : ((Finset.Icc (-⌈b⌉) ⌈b⌉).card : ℝ) = 2 * (⌈b⌉ : ℝ) + 1 := by exact_mod_cast h2
  have h5 : ((intAnnulus a b).card : ℝ) ≤ ((Finset.Icc (-⌈b⌉) ⌈b⌉).card : ℝ) := by
    exact_mod_cast h1
  linarith

private theorem smoothedTripleIntegral_le (W : Finset ℝ) {H B : ℝ} (hH : 0 < H) (hB : 0 < B)
    (m₁ m₂ m₃ : ℤ) : smoothedTripleIntegral W H B m₁ m₂ m₃ ≤ 6 * H * (W.card : ℝ) ^ 3 := by
  have hpt : ∀ v, ‖‖expSum W v‖ * smoothedExpSum W H B ((m₁ * v + m₃) / (m₂ * v)) *
      smoothedExpSum W H B ((m₁ * v + m₃) / m₂)‖ ≤ 4 * H * (W.card : ℝ) ^ 3 := by
    intro v
    set x := smoothedExpSum W H B ((m₁ * v + m₃) / (m₂ * v))
    set y := smoothedExpSum W H B ((m₁ * v + m₃) / m₂)
    have hx := smoothedExpSum_nonneg W H B ((m₁ * v + m₃) / (m₂ * v))
    have hy := smoothedExpSum_nonneg W H B ((m₁ * v + m₃) / m₂)
    have hx2 := smoothedExpSum_sq_le W hH hB ((m₁ * v + m₃) / (m₂ * v))
    have hy2 := smoothedExpSum_sq_le W hH hB ((m₁ * v + m₃) / m₂)
    have hR := norm_expSum_le_card W v
    have hxy : x * y ≤ 4 * H * (W.card : ℝ) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖expSum W v‖ * x * y = ‖expSum W v‖ * (x * y) := by ring
      _ ≤ (W.card : ℝ) * (4 * H * (W.card : ℝ) ^ 2) := by gcongr
      _ = 4 * H * (W.card : ℝ) ^ 3 := by ring
  calc smoothedTripleIntegral W H B m₁ m₂ m₃ ≤ ‖smoothedTripleIntegral W H B m₁ m₂ m₃‖ :=
        Real.le_norm_self _
    _ ≤ 4 * H * (W.card : ℝ) ^ 3 * |2 - 1 / 2| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => hpt v
    _ = 6 * H * (W.card : ℝ) ^ 3 := by norm_num; ring

private theorem smoothedTripleIntegral_nonneg (W : Finset ℝ) (H B : ℝ) (m₁ m₂ m₃ : ℤ) :
    0 ≤ smoothedTripleIntegral W H B m₁ m₂ m₃ :=
  intervalIntegral.integral_nonneg (by norm_num) fun v _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (smoothedExpSum_nonneg _ _ _ _))
      (smoothedExpSum_nonneg _ _ _ _)

private theorem sum_rotate {α β γ : Type*} (s : Finset α) (t : Finset β) (r : Finset γ)
    (F : α → β → γ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ r, F a b c = ∑ c ∈ r, ∑ b ∈ t, ∑ a ∈ s, F a b c :=
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ r, F a b c = ∑ b ∈ t, ∑ a ∈ s, ∑ c ∈ r, F a b c :=
        Finset.sum_comm
    _ = ∑ b ∈ t, ∑ c ∈ r, ∑ a ∈ s, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c ∈ r, ∑ b ∈ t, ∑ a ∈ s, F a b c := Finset.sum_comm

/-! ### Bounded $T$ -/

private theorem crude_bound (W : Finset ℝ) (N M₁ M : ℕ) {T H : ℝ} (hT1 : 1 ≤ T)
    (hTs : T < 1024) (hH0 : 0 < H) (hH2 : H ^ 2 ≤ T) (hM₁ : 1 ≤ M₁) (hM₁M : M₁ ≤ M)
    (hNM : (N : ℝ) * M ≤ T) (hw1 : 1 ≤ (W.card : ℝ)) (hwT : (W.card : ℝ) ≤ T + 1)
    (hB0 : 0 < (M : ℝ) * N) :
    H * ((N : ℝ) ^ 2 / M) * ∑ m₁ ∈ intAnnulus M₁ (2 * M₁), ∑ m₂ ∈ intAnnulus ((M : ℝ) / 8) (8 * M),
      ∑ m₃ ∈ intAnnulus ((M : ℝ) / 8) (8 * M), smoothedTripleIntegral W H (M * N) m₁ m₂ m₃ ≤
      15162 * 1024 * 1025 ^ 2 * (T ^ 2 * (W.card : ℝ) ^ ((3 : ℝ) / 2)) := by
  set w : ℝ := (W.card : ℝ) with hw
  have hw0 : 0 ≤ w := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM₁.trans hM₁M
  have hM₁R : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
  have hM₁MR : (M₁ : ℝ) ≤ M := by exact_mod_cast hM₁M
  set A₁ := intAnnulus M₁ (2 * M₁) with hA₁
  set Aa := intAnnulus ((M : ℝ) / 8) (8 * M) with hAa
  have hcardA₁ : (A₁.card : ℝ) ≤ 7 * M := by
    have := card_intAnnulus_le (M₁ : ℝ) (b := 2 * M₁) (by positivity); linarith
  have hcardA : (Aa.card : ℝ) ≤ 19 * M := by
    have := card_intAnnulus_le ((M : ℝ) / 8) (b := 8 * M) (by positivity); linarith
  have hSm1 : ∑ m₁ ∈ A₁, ∑ m₂ ∈ Aa, ∑ m₃ ∈ Aa, smoothedTripleIntegral W H (M * N) m₁ m₂ m₃ ≤
      (A₁.card : ℝ) * ((Aa.card : ℝ) * ((Aa.card : ℝ) * (6 * H * w ^ 3))) := by
    calc _ ≤ ∑ m₁ ∈ A₁, ∑ m₂ ∈ Aa, ∑ m₃ ∈ Aa, 6 * H * w ^ 3 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => smoothedTripleIntegral_le W hH0 hB0 _ _ _
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hSm2 : ∑ m₁ ∈ A₁, ∑ m₂ ∈ Aa, ∑ m₃ ∈ Aa, smoothedTripleIntegral W H (M * N) m₁ m₂ m₃ ≤
      15162 * M ^ 3 * H * w ^ 3 := by
    refine hSm1.trans ?_
    calc (A₁.card : ℝ) * ((Aa.card : ℝ) * ((Aa.card : ℝ) * (6 * H * w ^ 3)))
        ≤ (7 * M) * ((19 * M) * ((19 * M) * (6 * H * w ^ 3))) := by gcongr
      _ = 15162 * M ^ 3 * H * w ^ 3 := by ring
  have hw3 : w ^ 3 ≤ 1025 ^ 2 * w ^ ((3 : ℝ) / 2) := by
    have h1 : w ^ 3 = w ^ ((3 : ℝ) / 2) * w ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add (by linarith), show (3 : ℝ) / 2 + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have h2 : w ^ ((3 : ℝ) / 2) ≤ w ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
    rw [Real.rpow_natCast] at h2
    have h3 : w ^ 2 ≤ 1025 ^ 2 := pow_le_pow_left₀ hw0 (by linarith) 2
    have h4 : 0 ≤ w ^ ((3 : ℝ) / 2) := by positivity
    rw [h1]
    nlinarith
  have hNM2 : ((N : ℝ) * M) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hNM 2
  calc H * ((N : ℝ) ^ 2 / M) * ∑ m₁ ∈ A₁, ∑ m₂ ∈ Aa, ∑ m₃ ∈ Aa,
        smoothedTripleIntegral W H (M * N) m₁ m₂ m₃
      ≤ H * ((N : ℝ) ^ 2 / M) * (15162 * M ^ 3 * H * w ^ 3) := by gcongr
    _ = 15162 * H ^ 2 * ((N : ℝ) * M) ^ 2 * w ^ 3 := by field_simp
    _ ≤ 15162 * T * T ^ 2 * (1025 ^ 2 * w ^ ((3 : ℝ) / 2)) := by gcongr
    _ ≤ 15162 * 1024 * T ^ 2 * (1025 ^ 2 * w ^ ((3 : ℝ) / 2)) := by gcongr
    _ = 15162 * 1024 * 1025 ^ 2 * (T ^ 2 * w ^ ((3 : ℝ) / 2)) := by ring

/-! ### Large $T$ -/

private theorem mem_intAnnulus_M₁ {M₁ : ℕ} {m : ℤ} (hm : m ∈ intAnnulus M₁ (2 * M₁)) :
    (M₁ : ℤ) ≤ |m| ∧ |m| ≤ 64 * M₁ ∧ |m| ≤ ((2 * M₁ : ℕ) : ℤ) := by
  rw [intAnnulus, Finset.mem_filter] at hm
  obtain ⟨-, h1, h2⟩ := hm
  rw [← Int.cast_abs] at h1 h2
  have h1' : (M₁ : ℤ) ≤ |m| := by exact_mod_cast h1
  have h2' : |m| ≤ 2 * (M₁ : ℤ) := by exact_mod_cast h2
  push_cast
  omega

private theorem mem_intAnnulus_M {M : ℕ} {m : ℤ} (hm : m ∈ intAnnulus ((M : ℝ) / 8) (8 * M)) :
    (⌈(M : ℝ) / 8⌉₊ : ℤ) ≤ |m| ∧ |m| ≤ 64 * ⌈(M : ℝ) / 8⌉₊ ∧ |m| ≤ ((8 * M : ℕ) : ℤ) := by
  rw [intAnnulus, Finset.mem_filter] at hm
  obtain ⟨-, h1, h2⟩ := hm
  have hL' : ⌈(M : ℝ) / 8⌉₊ ≤ m.natAbs :=
    Nat.ceil_le.2 (by rw [Nat.cast_natAbs, Int.cast_abs]; exact h1)
  have hL'' : (M : ℝ) / 8 ≤ ⌈(M : ℝ) / 8⌉₊ := Nat.le_ceil _
  have h2' : |m| ≤ ((8 * M : ℕ) : ℤ) := by
    rw [← Int.cast_abs] at h2
    push_cast
    exact_mod_cast h2
  have h3 : |m| ≤ 64 * (⌈(M : ℝ) / 8⌉₊ : ℤ) := by
    have : ((|m| : ℤ) : ℝ) ≤ 64 * (⌈(M : ℝ) / 8⌉₊ : ℝ) := by rw [Int.cast_abs]; linarith
    exact_mod_cast this
  refine ⟨?_, h3, h2'⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hL'

-- The sum of the integrals $\tilde I_m$. If $\tilde R^2 = f$ for a continuous $f \ge 0$
-- supported in $[-32, 32]$ whose squared sums of affine images are at most $\Lambda$ for all
-- dyadic ranges up to $64 M$, and $\int_{1/2}^2 |R|^2 \le X$, then the sum of the $\tilde I_m$ in
-- the expansion of $S_3$ is at most $(38416\, X \Lambda)^{1/2}$.
private theorem sum_bound (W : Finset ℝ) (H B : ℝ) (M₁ M : ℕ) (hM₁ : 1 ≤ M₁) (hM₁M : M₁ ≤ M)
    (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfc : Continuous f) (hfabs : ∀ x, f x ≠ 0 → |x| ≤ 32)
    (hRf : ∀ x, smoothedExpSum W H B x ^ 2 = f x) {X Λ : ℝ} (hX0 : 0 < X) (hΛ0 : 0 < Λ)
    (hX : ∫ v in (1 / 2 : ℝ)..2, ‖expSum W v‖ ^ 2 ≤ X)
    (hΛb : ∀ K₁ K₂ K₃ : ℕ, K₁ ≤ 64 * M → K₂ ≤ 64 * M → K₃ ≤ 64 * M →
      affineIntegral f K₁ K₂ K₃ ≤ Λ) :
    ∑ m₁ ∈ intAnnulus M₁ (2 * M₁), ∑ m₂ ∈ intAnnulus ((M : ℝ) / 8) (8 * M),
      ∑ m₃ ∈ intAnnulus ((M : ℝ) / 8) (8 * M), smoothedTripleIntegral W H B m₁ m₂ m₃ ≤
      Real.sqrt (X * (38416 * Λ)) := by
  set A₁ := intAnnulus M₁ (2 * M₁) with hA₁
  set Aa := intAnnulus ((M : ℝ) / 8) (8 * M) with hAa
  set L : ℕ := ⌈(M : ℝ) / 8⌉₊ with hL
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM₁.trans hM₁M
  have hL1 : 1 ≤ L := Nat.one_le_ceil_iff.2 (by positivity)
  have hLM : L ≤ M := Nat.ceil_le.2 (by linarith)
  have hne : ∀ m ∈ Aa, m ≠ 0 := fun m hm => by
    have := (mem_intAnnulus_M hm).1
    rw [Int.abs_eq_natAbs] at this
    omega
  set I := A₁ ×ˢ Aa ×ˢ Aa with hI
  -- the second family of arguments
  have hQform : ∀ v : ℝ, ∑ m ∈ I, smoothedExpSum W H B ((m.1 * v + m.2.2) / m.2.1) ^ 2 =
      ∑ m₁ ∈ A₁, ∑ m₂ ∈ Aa, ∑ m₃ ∈ Aa, f ((m₁ * v + m₃) / m₂) := by
    intro v
    rw [hI, Finset.sum_product]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => hRf _
  have hQ : ∫ v in (1 / 2 : ℝ)..2,
      (∑ m ∈ I, smoothedExpSum W H B ((m.1 * v + m.2.2) / m.2.1) ^ 2) ^ 2 ≤ 9604 * Λ := by
    simp only [hQform]
    exact integral_sq_sum_affine_le f hf0 hfc hfabs A₁ Aa Aa M₁ L (8 * M) (64 * M) hM₁ hL1
      (fun m hm => ⟨(mem_intAnnulus_M₁ hm).1, (mem_intAnnulus_M₁ hm).2.1⟩)
      (fun m hm => ⟨(mem_intAnnulus_M hm).1, (mem_intAnnulus_M hm).2.1⟩)
      (fun m hm => (mem_intAnnulus_M hm).2.2) (by omega) (by omega) (by omega) hΛb
  -- the first family of arguments, after the inversion `u = 1 / v`
  set h : ℝ → ℝ := fun u => (∑ m₃ ∈ Aa, ∑ m₂ ∈ Aa, ∑ m₁ ∈ A₁, f ((m₃ * u + m₁) / m₂)) ^ 2
    with hh
  have hPform : ∀ v ∈ Set.uIcc (1 / 2 : ℝ) 2,
      (∑ m ∈ I, smoothedExpSum W H B ((m.1 * v + m.2.2) / (m.2.1 * v)) ^ 2) ^ 2 = h v⁻¹ := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num)] at hv
    have hv0 : v ≠ 0 := (by linarith [hv.1] : (0 : ℝ) < v).ne'
    simp only [hh]
    congr 1
    rw [hI, Finset.sum_product, ← sum_rotate]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m₂ hm₂ => Finset.sum_congr rfl fun m₃ _ => ?_
    rw [hRf]
    congr 1
    have : (m₂ : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hne m₂ hm₂)
    field_simp
    ring
  have hc : Continuous h :=
    (continuous_finsetSum _ fun m₃ _ => continuous_finsetSum _ fun m₂ _ =>
      continuous_finsetSum _ fun m₁ _ => hfc.comp (by fun_prop)).pow 2
  have hP : ∫ v in (1 / 2 : ℝ)..2,
      (∑ m ∈ I, smoothedExpSum W H B ((m.1 * v + m.2.2) / (m.2.1 * v)) ^ 2) ^ 2 ≤
        4 * (9604 * Λ) := by
    rw [intervalIntegral.integral_congr (g := fun v => h v⁻¹) fun v hv => hPform v hv]
    refine (integral_comp_inv_le hc.continuousOn fun x _ => sq_nonneg _).trans ?_
    gcongr
    exact integral_sq_sum_affine_le f hf0 hfc hfabs Aa Aa A₁ L L (2 * M₁) (64 * M) hL1 hL1
      (fun m hm => ⟨(mem_intAnnulus_M hm).1, (mem_intAnnulus_M hm).2.1⟩)
      (fun m hm => ⟨(mem_intAnnulus_M hm).1, (mem_intAnnulus_M hm).2.1⟩)
      (fun m hm => (mem_intAnnulus_M₁ hm).2.2) (by omega) (by omega) (by omega) hΛb
  have hSmI : ∑ m₁ ∈ A₁, ∑ m₂ ∈ Aa, ∑ m₃ ∈ Aa, smoothedTripleIntegral W H B m₁ m₂ m₃ =
      ∑ m ∈ I, smoothedTripleIntegral W H B m.1 m.2.1 m.2.2 := by
    rw [hI, Finset.sum_product]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_product]
  rw [hSmI]
  exact sum_tripleIntegral_le W H B I
    (fun m hm => hne _ (Finset.mem_product.1 (Finset.mem_product.1 hm).2).1) hX0
    (by positivity) hX (hP.trans (by linarith)) (hQ.trans (by linarith))

-- The final exponent bookkeeping, with $p = |W|^{3/2}$, $q = |W|^{1/2}$, $r = E(W)^{1/2}$,
-- $t = T^{\eta/4}$, $s = T^{3\eta'}$, $P = T^{5\eta'}$ and $e = T^{\eta}$.
private theorem final_algebra {T N M H w E e t s P p q r D₂ D₂' D₃ D₄ Sm : ℝ}
    (hT0 : 0 ≤ T) (hN0 : 0 ≤ N) (hM0 : 0 < M) (hH0 : 0 ≤ H) (hw0 : 0 ≤ w) (hE0 : 0 ≤ E)
    (he0 : 0 ≤ e) (ht0 : 0 ≤ t) (hs0 : 0 ≤ s) (hP0 : 0 ≤ P) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hr0 : 0 ≤ r) (hp : p ^ 2 = w ^ 3) (hq : q ^ 2 = w) (hr : r ^ 2 = E)
    (hD₂ : 0 < D₂) (hD₂' : 0 < D₂') (hD₃ : 0 < D₃) (hD₄ : 0 < D₄)
    (hNM : N * M ≤ T) (hH4 : H ^ 4 ≤ P) (hH2 : H ^ 2 * s = P) (hexp : t * P ≤ e ^ 2)
    (hSm : Sm ≤ Real.sqrt (D₂ * w * (38416 * (D₄ * t * ((64 * M) ^ 6 * (4 * H * (D₂' * w)) ^ 2 +
      (64 * M) ^ 4 * (D₃ * s * E)))))) :
    H * (N ^ 2 / M) * Sm ≤ Real.sqrt (38416 * D₂ * D₄ * (64 ^ 6 * 16 * D₂' ^ 2 + 64 ^ 4 * D₃)) *
      e * (T ^ 2 * p + T * N * q * r) := by
  set c₀ := 38416 * D₂ * D₄ * (64 ^ 6 * 16 * D₂' ^ 2 + 64 ^ 4 * D₃) with hc₀
  set Y := D₂ * w * (38416 * (D₄ * t * ((64 * M) ^ 6 * (4 * H * (D₂' * w)) ^ 2 +
      (64 * M) ^ 4 * (D₃ * s * E)))) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hNM2 : (N * M) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hNM 2
  have hNM4 : (N * M) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by positivity) hNM 4
  have key : (H * (N ^ 2 / M)) ^ 2 * Y ≤ (Real.sqrt c₀ * e * (T ^ 2 * p + T * N * q * r)) ^ 2 := by
    have e1 : (H * (N ^ 2 / M)) ^ 2 * Y = 38416 * D₂ * D₄ * t * (64 ^ 6 * 16 * D₂' ^ 2 * H ^ 4 *
        (N * M) ^ 4 * w ^ 3 + 64 ^ 4 * D₃ * (H ^ 2 * s) * (N * M) ^ 2 * N ^ 2 * w * E) := by
      rw [hY]; field_simp; ring
    rw [e1, hH2]
    calc 38416 * D₂ * D₄ * t * (64 ^ 6 * 16 * D₂' ^ 2 * H ^ 4 * (N * M) ^ 4 * w ^ 3 +
          64 ^ 4 * D₃ * P * (N * M) ^ 2 * N ^ 2 * w * E)
        ≤ 38416 * D₂ * D₄ * t * (64 ^ 6 * 16 * D₂' ^ 2 * P * T ^ 4 * w ^ 3 +
          64 ^ 4 * D₃ * P * T ^ 2 * N ^ 2 * w * E) := by gcongr
      _ ≤ c₀ * (t * P) * (T ^ 4 * w ^ 3 + T ^ 2 * N ^ 2 * w * E) := by
          have h1 : c₀ * (t * P) * (T ^ 4 * w ^ 3 + T ^ 2 * N ^ 2 * w * E) -
              38416 * D₂ * D₄ * t * (64 ^ 6 * 16 * D₂' ^ 2 * P * T ^ 4 * w ^ 3 +
                64 ^ 4 * D₃ * P * T ^ 2 * N ^ 2 * w * E) =
              38416 * D₂ * D₄ * t * P * (64 ^ 4 * D₃ * T ^ 4 * w ^ 3 +
                64 ^ 6 * 16 * D₂' ^ 2 * T ^ 2 * N ^ 2 * w * E) := by
            rw [hc₀]; ring
          have h2 : 0 ≤ 38416 * D₂ * D₄ * t * P * (64 ^ 4 * D₃ * T ^ 4 * w ^ 3 +
              64 ^ 6 * 16 * D₂' ^ 2 * T ^ 2 * N ^ 2 * w * E) := by positivity
          linarith
      _ ≤ c₀ * e ^ 2 * (T ^ 4 * w ^ 3 + T ^ 2 * N ^ 2 * w * E) := by gcongr
      _ ≤ c₀ * e ^ 2 * (T ^ 2 * p + T * N * q * r) ^ 2 := by
          gcongr
          have h1 : (T ^ 2 * p + T * N * q * r) ^ 2 = T ^ 4 * p ^ 2 +
              2 * (T ^ 2 * p) * (T * N * q * r) + T ^ 2 * N ^ 2 * q ^ 2 * r ^ 2 := by ring
          rw [h1, hp, hq, hr]
          have h2 : 0 ≤ 2 * (T ^ 2 * p) * (T * N * q * r) := by positivity
          linarith
      _ = (Real.sqrt c₀ * e * (T ^ 2 * p + T * N * q * r)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc H * (N ^ 2 / M) * Sm ≤ H * (N ^ 2 / M) * Real.sqrt Y := by gcongr
    _ = Real.sqrt ((H * (N ^ 2 / M)) ^ 2 * Y) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ (H * (N ^ 2 / M)) ^ 2) Y,
          Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt c₀ * e * (T ^ 2 * p + T * N * q * r) :=
        Real.sqrt_le_iff.2 ⟨by positivity, key⟩

-- The case of large $T$. Once $T \ge 1024$, the bump $\psi_{[1/16, 16]}$ equals $1$ on the
-- support of $\tilde R$, so $\tilde R^2 = f = \psi_{[1/16,16]} \tilde R^2$; Proposition 9.1 applies
-- to $f$ thanks to the Fourier decay of Lemma 8.4, and the moments of $\tilde R$ bound
-- $\int f$ and $\int f^2$.
private theorem large_case (W : Finset ℝ) (N M₁ M : ℕ) {T η η' θ C₂ C₂' C₃ C₄ : ℝ}
    (A : ℕ → ℝ) (hη'0 : 0 < η') (hη'θ : η' ≤ θ) (hη'η : η' ≤ η / 8)
    (hη'4 : η' ≤ 1 / 4) (hTl : 1024 ≤ T) (hN1 : 1 ≤ (N : ℝ)) (hTN : T ^ ((3 : ℝ) / 4) ≤ N)
    (hM₁ : 1 ≤ M₁) (hM₁M : M₁ ≤ M) (hMN : (M : ℝ) * N ≤ T) (hw1 : 1 ≤ (W.card : ℝ))
    (hX2 : ∫ v in (2 : ℝ)⁻¹..2, ‖expSum W v‖ ^ 2 ≤ C₂ * W.card)
    (hX8 : ∫ v in (8 : ℝ)⁻¹..8, ‖expSum W v‖ ^ 2 ≤ C₂' * W.card)
    (hL4 : ∫ u, smoothedExpSum W (T ^ η') (M * N) u ^ 4 ≤ C₃ * T ^ (3 * η') * energy W)
    (hdec : ∀ (j : ℕ) (S ξ : ℝ),
      (∀ u, radialBump (1 / 16) 16 u * smoothedExpSum W (T ^ η') (M * N) u ^ 2 ≤ S) →
      |ξ| ^ j * ‖𝓕 (fun u : ℝ =>
        ((radialBump (1 / 16) 16 u * smoothedExpSum W (T ^ η') (M * N) u ^ 2 : ℝ) : ℂ)) ξ‖ ≤
        A j * T ^ η' * T ^ j * S)
    (h91s : ∀ (S : ℝ) (M' : ℕ) (f : ℝ → ℝ), 1 ≤ M' → Continuous f → (∀ u, 0 ≤ f u) →
      (∀ u, f u ≠ 0 → u ∈ Set.Icc (32 : ℝ)⁻¹ 32) → (∀ u, f u ≤ S) → (∃ u, f u = S) →
      (∀ (j : ℕ) (ξ : ℝ), |ξ| ^ j * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤ |A j| * T ^ θ * T ^ j * S) →
      ∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M' → M₂ ≤ M' → M₃ ≤ M' →
        affineIntegral f M₁ M₂ M₃ ≤
          C₄ * T ^ (η / 4) * ((M' : ℝ) ^ 6 * (∫ u, f u) ^ 2 + (M' : ℝ) ^ 4 * ∫ u, f u ^ 2)) :
    T ^ η' * ((N : ℝ) ^ 2 / M) * ∑ m₁ ∈ intAnnulus M₁ (2 * M₁),
      ∑ m₂ ∈ intAnnulus ((M : ℝ) / 8) (8 * M), ∑ m₃ ∈ intAnnulus ((M : ℝ) / 8) (8 * M),
        smoothedTripleIntegral W (T ^ η') (M * N) m₁ m₂ m₃ ≤
      Real.sqrt (38416 * max C₂ 1 * max C₄ 1 * (64 ^ 6 * 16 * max C₂' 1 ^ 2 + 64 ^ 4 * max C₃ 1)) *
        T ^ η * (T ^ 2 * (W.card : ℝ) ^ ((3 : ℝ) / 2) +
          T * N * (W.card : ℝ) ^ ((1 : ℝ) / 2) * (energy W : ℝ) ^ ((1 : ℝ) / 2)) := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  set w : ℝ := (W.card : ℝ) with hw
  set E : ℝ := (energy W : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hw0 : 0 ≤ w := by linarith
  set D₂ := max C₂ 1 with hD₂
  set D₂' := max C₂' 1 with hD₂'
  set D₃ := max C₃ 1 with hD₃
  set D₄ := max C₄ 1 with hD₄
  have hD₂0 : 0 < D₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hD₂'0 : 0 < D₂' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hD₃0 : 0 < D₃ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hD₄0 : 0 < D₄ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM₁.trans hM₁M
  set H := T ^ η' with hH
  set B : ℝ := M * N with hB
  have hH0 : 0 < H := Real.rpow_pos_of_pos hT0 _
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 < B := by linarith
  -- `32 H ≤ B`, so that the support of `R̃` lies in `[1/16, 16]`
  have h32 : 32 * H ≤ B := by
    have h1 : H ≤ T ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hT1 hη'4
    have h2 : (32 : ℝ) ≤ T ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc (32 : ℝ) = Real.sqrt 1024 := by
            rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hTl
    have h3 : T ^ ((3 : ℝ) / 4) = T ^ ((1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hT0]; norm_num
    have h4 : (N : ℝ) ≤ B := by rw [hB]; nlinarith
    have h5 : 0 ≤ T ^ ((1 : ℝ) / 4) := by positivity
    nlinarith
  have hHB : 2 * H / B ≤ 1 / 16 := by rw [div_le_iff₀ hB0]; linarith
  have hHB0 : 0 ≤ 2 * H / B := by positivity
  set f : ℝ → ℝ := fun u => radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2 with hf
  have hRf : ∀ x, smoothedExpSum W H B x ^ 2 = f x := by
    intro x
    by_cases hx : x ∈ Set.Icc (1 / 16 : ℝ) 16
    · simp only [hf, radialBump_eq_one (by norm_num) (by norm_num) hx.1 hx.2, one_mul]
    · have : x ∉ Set.Icc (1 / 8 - 2 * H / B) (8 + 2 * H / B) := fun h =>
        hx ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [hf, smoothedExpSum_eq_zero W hH0 hB0 this]
      ring
  have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (radialBump_nonneg _ _ _) (sq_nonneg _)
  have hfc : Continuous f := (continuous_radialBump _ _).mul (continuous_smoothedExpSum_sq W H B)
  have hfsupp : ∀ x, f x ≠ 0 → x ∈ Set.Icc (32 : ℝ)⁻¹ 32 := by
    intro x hx
    by_contra h
    apply hx
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · simp only [hf, radialBump_eq_zero_of_le (by norm_num : (0 : ℝ) < 1 / 16)
        (by norm_num at h ⊢; linarith : x ≤ 1 / 16 / 2), zero_mul]
    · simp only [hf, radialBump_eq_zero_of_ge (by norm_num : (0 : ℝ) < 16)
        (by linarith : 2 * 16 ≤ x), zero_mul]
  have hfabs : ∀ x, f x ≠ 0 → |x| ≤ 32 := fun x hx => by
    obtain ⟨h1, h2⟩ := hfsupp x hx
    rw [abs_le]
    exact ⟨by linarith [show (0 : ℝ) < 32⁻¹ by norm_num], h2⟩
  have hfcs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_Icc (a := (32 : ℝ)⁻¹) (b := 32)) fun x hx => by
      by_contra h
      exact hx (hfsupp x h)
  obtain ⟨x₀, hx₀⟩ := hfc.exists_forall_ge_of_hasCompactSupport hfcs
  have hdecay : ∀ (j : ℕ) (ξ : ℝ),
      |ξ| ^ j * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤ |A j| * T ^ θ * T ^ j * f x₀ := by
    intro j ξ
    refine (hdec j (f x₀) ξ hx₀).trans ?_
    have h1 : A j * T ^ η' ≤ |A j| * T ^ θ := mul_le_mul (le_abs_self _)
      (Real.rpow_le_rpow_of_exponent_le hT1 hη'θ) (by positivity) (abs_nonneg _)
    have h2 : 0 ≤ T ^ j * f x₀ := mul_nonneg (by positivity) (hf0 x₀)
    calc A j * T ^ η' * T ^ j * f x₀ = A j * T ^ η' * (T ^ j * f x₀) := by ring
      _ ≤ |A j| * T ^ θ * (T ^ j * f x₀) := mul_le_mul_of_nonneg_right h1 h2
      _ = |A j| * T ^ θ * T ^ j * f x₀ := by ring
  have h91f := h91s (f x₀) (64 * M) f (by omega) hfc hf0 hfsupp hx₀ ⟨x₀, rfl⟩ hdecay
  -- the moments of `f`
  have hI1 : ∫ u, f u ≤ 4 * H * (D₂' * w) := by
    rw [show (∫ u, f u) = ∫ u, smoothedExpSum W H B u ^ 2 from
      integral_congr_ae (Filter.Eventually.of_forall fun u => (hRf u).symm)]
    refine (integral_smoothedExpSum_sq_le W hH0 hB0).trans ?_
    gcongr
    exact hX8.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
  have hI10 : 0 ≤ ∫ u, f u := integral_nonneg hf0
  have hI2 : ∫ u, f u ^ 2 ≤ D₃ * T ^ (3 * η') * E := by
    rw [show (∫ u, f u ^ 2) = ∫ u, smoothedExpSum W H B u ^ 4 from
      integral_congr_ae (Filter.Eventually.of_forall fun u => by
        simp only [← hRf u]; ring)]
    refine hL4.trans ?_
    gcongr
    exact le_max_left _ _
  have hI20 : 0 ≤ ∫ u, f u ^ 2 := integral_nonneg fun u => sq_nonneg _
  set Λ : ℝ := D₄ * T ^ (η / 4) * ((64 * (M : ℝ)) ^ 6 * (4 * H * (D₂' * w)) ^ 2 +
    (64 * (M : ℝ)) ^ 4 * (D₃ * T ^ (3 * η') * E)) with hΛ
  have hTe4 : 0 < T ^ (η / 4) := Real.rpow_pos_of_pos hT0 _
  have hTe3 : 0 < T ^ (3 * η') := Real.rpow_pos_of_pos hT0 _
  have hΛ0 : 0 < Λ := by
    rw [hΛ]
    refine mul_pos (mul_pos hD₄0 hTe4) (add_pos_of_pos_of_nonneg ?_ ?_)
    · exact mul_pos (pow_pos (by linarith) 6)
        (pow_pos (mul_pos (mul_pos (by norm_num) hH0) (mul_pos hD₂'0 (by linarith))) 2)
    · exact mul_nonneg (pow_nonneg (by linarith) 4) (mul_nonneg (mul_nonneg hD₃0.le hTe3.le) hE0)
  have hΛb : ∀ K₁ K₂ K₃ : ℕ, K₁ ≤ 64 * M → K₂ ≤ 64 * M → K₃ ≤ 64 * M →
      affineIntegral f K₁ K₂ K₃ ≤ Λ := by
    intro K₁ K₂ K₃ h1 h2 h3
    refine (h91f K₁ K₂ K₃ h1 h2 h3).trans ?_
    push_cast
    have hin : (64 * (M : ℝ)) ^ 6 * (∫ u, f u) ^ 2 + (64 * (M : ℝ)) ^ 4 * ∫ u, f u ^ 2 ≤
        (64 * (M : ℝ)) ^ 6 * (4 * H * (D₂' * w)) ^ 2 +
          (64 * (M : ℝ)) ^ 4 * (D₃ * T ^ (3 * η') * E) := by gcongr
    have hin0 : 0 ≤ (64 * (M : ℝ)) ^ 6 * (∫ u, f u) ^ 2 + (64 * (M : ℝ)) ^ 4 * ∫ u, f u ^ 2 := by
      positivity
    calc C₄ * T ^ (η / 4) * ((64 * (M : ℝ)) ^ 6 * (∫ u, f u) ^ 2 +
          (64 * (M : ℝ)) ^ 4 * ∫ u, f u ^ 2)
        ≤ D₄ * T ^ (η / 4) * ((64 * (M : ℝ)) ^ 6 * (∫ u, f u) ^ 2 +
          (64 * (M : ℝ)) ^ 4 * ∫ u, f u ^ 2) := by
          gcongr
          exact le_max_left _ _
      _ ≤ Λ := by rw [hΛ]; gcongr
  have hX : ∫ v in (1 / 2 : ℝ)..2, ‖expSum W v‖ ^ 2 ≤ D₂ * w := by
    rw [show ((1 : ℝ) / 2) = 2⁻¹ by norm_num]
    exact hX2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
  have hSm := sum_bound W H B M₁ M hM₁ hM₁M f hf0 hfc hfabs hRf
    (mul_pos hD₂0 (by linarith)) hΛ0 hX hΛb
  -- exponent bookkeeping
  have hH4 : H ^ 4 ≤ T ^ (5 * η') := by
    rw [hH, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith)
  have hH2 : H ^ 2 * T ^ (3 * η') = T ^ (5 * η') := by
    rw [hH, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    congr 1; push_cast; ring
  have hexp : T ^ (η / 4) * T ^ (5 * η') ≤ (T ^ η) ^ 2 := by
    rw [← Real.rpow_add hT0, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith)
  have hp : (w ^ ((3 : ℝ) / 2)) ^ 2 = w ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw0,
      show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hq : (w ^ ((1 : ℝ) / 2)) ^ 2 = w := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hw0]
  have hr : (E ^ ((1 : ℝ) / 2)) ^ 2 = E := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hE0]
  have hNM : (N : ℝ) * M ≤ T := by linarith
  exact final_algebra hT0.le (Nat.cast_nonneg _) (by linarith) hH0.le hw0 hE0
    (Real.rpow_pos_of_pos hT0 _).le hTe4.le hTe3.le (Real.rpow_pos_of_pos hT0 _).le
    (Real.rpow_nonneg hw0 _) (Real.rpow_nonneg hw0 _) (Real.rpow_nonneg hE0 _) hp hq hr hD₂0
    hD₂'0 hD₃0 hD₄0 hNM hH4 hH2 hexp hSm

/-! ### The refined bound -/

/-- **Refined bound for $S_3$ from its inputs.** The refined bound
$|S_3| \le C T^{\eta} (T^2 |W|^{3/2} + T N |W|^{1/2} E(W)^{1/2})$, for $T^{\varepsilon}$-separated
sets $W$ contained in an interval of length $T$ and $T^{3/4} \le N \le T$, follows from the
expansion of $S_3$ (Proposition 7.2), the second moment of $R$ (Lemma 8.2), the fourth moment of
$\tilde R$ (Lemma 8.3), the Fourier decay of $\psi \tilde R^2$ (Lemma 8.4) and the
equidistribution of sums over affine images (Proposition 9.1).

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 10.1)][guth2024largevalues]. -/
public theorem refinedThreeTailBound_of_expansion_of_moments (h72 : ThreeTailExpansionBound)
    (h82 : ExpSumL2Bound) (h83 : ExpSumL4Bound) (h84 : SmoothedExpSumFourierDecay)
    (h91 : AffineEquidistribution) : RefinedThreeTailBound := by
  intro ε hε η hη
  obtain ⟨θ, hθ, h91'⟩ := h91 32 (by norm_num) (η / 4) (by positivity)
  set η' := min θ (min (η / 8) (1 / 4)) with hη'def
  have hη'0 : 0 < η' := lt_min hθ (lt_min (by positivity) (by norm_num))
  have hη'θ : η' ≤ θ := min_le_left _ _
  have hη'η : η' ≤ η / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'4 : η' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁, hC₁⟩ := h72 ε hε η' hη'0
  obtain ⟨C₂, hC₂⟩ := h82 ε hε 2 (by norm_num)
  obtain ⟨C₂', hC₂'⟩ := h82 ε hε 8 (by norm_num)
  obtain ⟨C₃, hC₃⟩ := h83 η' hη'0 1 le_rfl
  choose A hA using h84 η' hη'0
  obtain ⟨C₄, hC₄⟩ := h91' fun j => |A j|
  set c₀ : ℝ := 38416 * max C₂ 1 * max C₄ 1 * (64 ^ 6 * 16 * max C₂' 1 ^ 2 + 64 ^ 4 * max C₃ 1)
    with hc₀
  refine ⟨|C₁| * (Real.sqrt c₀ + 10 ^ 14), ?_⟩
  intro N T T₀ W hN hNT hTN hW hsep
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hTη : 1 ≤ T ^ η := Real.one_le_rpow hT1 hη.le
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · have : cubicPiece3 N ∅ = 0 := by simp [cubicPiece3, tripleSum]
    rw [this, norm_zero]
    positivity
  have hsep1 : Separated W 1 := fun s hs t ht hst =>
    (Real.one_le_rpow hT1 hε.le).trans (hsep s hs t ht hst)
  have hw1 : 1 ≤ (W.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hWne
  have hwT : (W.card : ℝ) ≤ T + 1 :=
    card_le_add_one_of_separated (by linarith) hW hsep1
  set Z := T ^ 2 * (W.card : ℝ) ^ ((3 : ℝ) / 2) +
    T * N * (W.card : ℝ) ^ ((1 : ℝ) / 2) * (energy W : ℝ) ^ ((1 : ℝ) / 2) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hZa : T ^ 2 * (W.card : ℝ) ^ ((3 : ℝ) / 2) ≤ Z := by
    have : 0 ≤ T * N * (W.card : ℝ) ^ ((1 : ℝ) / 2) * (energy W : ℝ) ^ ((1 : ℝ) / 2) := by
      positivity
    linarith
  have hZ1 : 1 ≤ Z := by
    have h1 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
    have h2 : 1 ≤ (W.card : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hw1 (by norm_num)
    nlinarith
  have hQ1 : 1 ≤ T ^ η * Z := one_le_mul_of_one_le_of_one_le hTη hZ1
  -- the expansion of `S₃`
  obtain ⟨M₁, M, hM₁, hM₁M, hMN, hS⟩ := hC₁ N T T₀ W hN hNT hTN hW hsep
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM₁.trans hM₁M
  have hNM : (N : ℝ) * M ≤ T := by linarith
  set Sm := ∑ m₁ ∈ intAnnulus M₁ (2 * M₁), ∑ m₂ ∈ intAnnulus ((M : ℝ) / 8) (8 * M),
    ∑ m₃ ∈ intAnnulus ((M : ℝ) / 8) (8 * M), smoothedTripleIntegral W (T ^ η') (M * N) m₁ m₂ m₃
    with hSm
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => smoothedTripleIntegral_nonneg _ _ _ _ _ _
  have hH0 : 0 < T ^ η' := Real.rpow_pos_of_pos hT0 _
  have hT100 : T ^ (-100 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
  have hS' : ‖cubicPiece3 N W‖ ≤ |C₁| * (T ^ η' * ((N : ℝ) ^ 2 / M) * Sm) + |C₁| := by
    have h1 : C₁ * T ^ η' * ((N : ℝ) ^ 2 / M) * Sm ≤
        |C₁| * (T ^ η' * ((N : ℝ) ^ 2 / M) * Sm) := by
      rw [show C₁ * T ^ η' * ((N : ℝ) ^ 2 / M) * Sm = C₁ * (T ^ η' * ((N : ℝ) ^ 2 / M) * Sm) by
        ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h2 : C₁ * T ^ (-100 : ℝ) ≤ |C₁| := by
      calc C₁ * T ^ (-100 : ℝ) ≤ |C₁| * T ^ (-100 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₁| * 1 := by gcongr
        _ = |C₁| := mul_one _
    linarith
  have hgoal : T ^ η' * ((N : ℝ) ^ 2 / M) * Sm + 1 ≤ (Real.sqrt c₀ + 10 ^ 14) * T ^ η * Z := by
    have hsq0 : 0 ≤ Real.sqrt c₀ * T ^ η * Z := by positivity
    rcases lt_or_ge T 1024 with hTs | hTl
    · have hH2 : (T ^ η') ^ 2 ≤ T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
        calc T ^ (η' * ((2 : ℕ) : ℝ)) ≤ T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith)
          _ = T := Real.rpow_one T
      have hmain := crude_bound W N M₁ M hT1 hTs hH0 hH2 hM₁ hM₁M hNM hw1 hwT (by positivity)
      have hTZ : T ^ 2 * (W.card : ℝ) ^ ((3 : ℝ) / 2) ≤ T ^ η * Z :=
        hZa.trans (le_mul_of_one_le_left hZ0 hTη)
      nlinarith
    · have hB1 : (1 : ℝ) ≤ M * N := by nlinarith
      have hBT : (M : ℝ) * N ≤ T := hMN
      have hdec : ∀ (j : ℕ) (S ξ : ℝ),
          (∀ u, radialBump (1 / 16) 16 u * smoothedExpSum W (T ^ η') (M * N) u ^ 2 ≤ S) →
          |ξ| ^ j * ‖𝓕 (fun u : ℝ =>
            ((radialBump (1 / 16) 16 u * smoothedExpSum W (T ^ η') (M * N) u ^ 2 : ℝ) : ℂ)) ξ‖ ≤
            A j * T ^ η' * T ^ j * S := fun j S ξ hS =>
        hA j T (M * N) T₀ S ξ W hT1 hB1 hBT hW hS
      have hL4 : ∫ u, smoothedExpSum W (T ^ η') (M * N) u ^ 4 ≤ C₃ * T ^ (3 * η') * energy W :=
        (hC₃ T (M * N) T₀ W hT1 hB1 hW hsep1).2
      have hmain : T ^ η' * ((N : ℝ) ^ 2 / M) * Sm ≤ Real.sqrt c₀ * T ^ η * Z :=
        large_case W N M₁ M A hη'0 hη'θ hη'η hη'4 hTl hN1 hTN hM₁ hM₁M hMN hw1
          (hC₂ T T₀ W hT1 hW hsep) (hC₂' T T₀ W hT1 hW hsep) hL4 hdec
          (fun S M' f hM' => hC₄ T S M' f hT1 hM')
      linarith
  calc ‖cubicPiece3 N W‖ ≤ |C₁| * (T ^ η' * ((N : ℝ) ^ 2 / M) * Sm) + |C₁| := hS'
    _ = |C₁| * (T ^ η' * ((N : ℝ) ^ 2 / M) * Sm + 1) := by ring
    _ ≤ |C₁| * ((Real.sqrt c₀ + 10 ^ 14) * T ^ η * Z) := by gcongr
    _ = |C₁| * (Real.sqrt c₀ + 10 ^ 14) * T ^ η * Z := by ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
