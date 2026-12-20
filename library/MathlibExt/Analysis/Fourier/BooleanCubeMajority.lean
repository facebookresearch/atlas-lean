/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import MathlibExt.Complexity.GaussianQuadrantSlopes
import MathlibExt.Complexity.GaussianThresholdDependenceSign
import MathlibExt.Probability.Distributions.StdGaussianHyperplane
import MathlibExt.Probability.Hypercontractivity.BooleanCube
import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority Is Stablest

We compare one correlated bit at a time with the Gaussian quadrant function. Taking
its correlation strictly larger than the bit correlation makes the second derivative
bound strict. On a compact square it therefore handles all sufficiently small steps
without error. Hypercontractivity controls the large steps after smoothing; averaging
out the coordinates makes the resulting second moments telescope.
-/

@[expose] public section

namespace BooleanCube

open scoped BigOperators

namespace Majority

open Real Set MeasureTheory ProbabilityTheory Filter MathlibExt.Complexity
open MathlibExt.Probability.Distributions.StdGaussianHyperplane
open scoped Topology

noncomputable section

private abbrev γ := gaussianReal 0 1
private abbrev Φ := cdf γ
private abbrev φ := gaussianPDFReal 0 1
private abbrev Q := cdfQuantile γ

private def quadrant (R a b : ℝ) : ℝ :=
  (γ.prod γ).real {z | z.1 ≤ Q a ∧ R * z.1 + √(1 - R ^ 2) * z.2 ≤ Q b}

private lemma cdf_Q {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : Φ (Q a) = a :=
  cdf_cdfQuantile_eq_of_continuous γ (continuous_cdf_gaussianReal 0 one_ne_zero) ha

private lemma density_pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma Q_deriv {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Q (φ (Q a))⁻¹ a := by
  have strict := strictMono_cdf_gaussianReal (0 : ℝ) (v := 1) one_ne_zero
  have inv : ∀ᶠ z in 𝓝 a, Φ (Q z) = z := (isOpen_Ioo.eventually_mem ha).mono fun _ => cdf_Q
  refine HasDerivAt.of_local_left_inverse ?_ (hasDerivAt_stdNormal_cdf _) (density_pos _).ne' inv
  refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [inv, lt_mem_nhds ((strict ht).trans_eq (cdf_Q ha))] with z hz h
    exact strict.lt_iff_lt.mp (h.trans_eq hz.symm)
  · filter_upwards [inv, gt_mem_nhds ((cdf_Q ha).symm.trans_lt (strict ht))] with z hz h
    exact strict.lt_iff_lt.mp (hz.trans_lt h)

variable {R r : ℝ}

private lemma variance_pos (hR : R ∈ Ioo (0 : ℝ) 1) : 0 < 1 - R ^ 2 := by
  nlinarith [hR.1, hR.2]

private lemma mul_le_quadrant (hR : R ∈ Ioo (0 : ℝ) 1) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) : a * b ≤ quadrant R a b := by
  have h := gaussian_threshold_dependence_sign R (Q a) (Q b) ⟨by linarith [hR.1], hR.2⟩
  exact le_of_lt ((h.1.trans (congrArg₂ (· * ·) (cdf_Q ha) (cdf_Q hb))).symm.trans_lt
    (h.2.1 hR.1))

private lemma quadrant_measurable (R a b : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ≤ a ∧ R * p.1 + √(1 - R ^ 2) * p.2 ≤ b} := by
  rw [Set.ofPred_and]
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

private lemma quadrant_half (hR : R ∈ Ioo (0 : ℝ) 1) :
    quadrant R (1 / 2) (1 / 2) = 1 / 4 + arcsin R / (2 * π) := by
  have hz : Q (1 / 2) = 0 := (strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero).injective
    ((cdf_Q (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)).trans cdf_gaussianReal_zero.symm)
  let μ := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let v := R • u + √(1 - R ^ 2) • w
  have he := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have hu : ‖u‖ = 1 := he.1 0
  have hw : ‖w‖ = 1 := he.1 1
  have huw : inner ℝ u w = 0 := he.2 (by decide)
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [v]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      huw, norm_smul, norm_smul, hu, hw, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
      sq_abs, sq_abs, sq_sqrt (variance_pos hR).le]
    ring
  have huv : inner ℝ u v = R := by
    simp [v, inner_add_right, real_inner_smul_right, hu, huw]
  have hp := stdGaussian_pos_pos hu hv
  rw [huv] at hp
  unfold quadrant
  rw [hz, ← map_inner_pair_stdGaussian (show ‖-u‖ = 1 by simpa using hu)
    (show ‖-w‖ = 1 by simpa using hw) (by simpa using huw),
    map_measureReal_apply (by fun_prop) (quadrant_measurable R 0 0)]
  refine Eq.trans (measureReal_congr ?_) hp
  have hnu : ∀ᵐ x ∂μ, inner ℝ u x ≠ 0 := ae_iff.mpr (by simpa using stdGaussian_inner_eq_zero hu)
  have hnv : ∀ᵐ x ∂μ, inner ℝ v x ≠ 0 := ae_iff.mpr (by simpa using stdGaussian_inner_eq_zero hv)
  filter_upwards [hnu, hnv] with x hx hy
  simp only [mem_preimage, mem_ofPred_eq, inner_neg_left, neg_nonpos, mul_neg, ← neg_add,
    ← real_inner_smul_left, ← inner_add_left]
  exact and_congr ⟨fun h => lt_of_le_of_ne h hx.symm, le_of_lt⟩
    ⟨fun h => lt_of_le_of_ne h hy.symm, le_of_lt⟩

-- Connect the product-law formulation to the density formulation of the partial derivatives.
private lemma quadrant_eq (hR : R ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    quadrant R a b = ∫ x in Iic (Q a), ∫ y in Iic (Q b),
      φ x * gaussianPDFReal (R * x) (1 - R ^ 2).toNNReal y := by
  let V := (1 - R ^ 2).toNNReal
  have hv : (V : ℝ) = 1 - R ^ 2 := Real.coe_toNNReal _ (variance_pos hR).le
  have hv' : V ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv
    exact (variance_pos hR).ne hv
  let S := {z : ℝ × ℝ | z.1 ≤ Q a ∧ R * z.1 + √(1 - R ^ 2) * z.2 ≤ Q b}
  have hm : MeasurableSet S := quadrant_measurable R (Q a) (Q b)
  change (γ.prod γ).real S = _
  rw [← integral_indicator_one hm, integral_prod (S.indicator 1) (by
      exact (integrable_const (1 : ℝ)).indicator hm),
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [smul_eq_mul]
  by_cases hx : x ≤ Q a
  · rw [indicator_of_mem (show x ∈ Iic (Q a) from hx), integral_const_mul]
    congr 1
    have hi : (fun y => S.indicator 1 (x, y)) =
        (Iic ((Q b - R * x) / √(1 - R ^ 2))).indicator (1 : ℝ → ℝ) := by
      ext y
      have hy : R * x + √(1 - R ^ 2) * y ≤ Q b ↔ y ≤ (Q b - R * x) / √(1 - R ^ 2) := by
        rw [le_div_iff₀ (sqrt_pos.mpr (variance_pos hR))]
        constructor <;> intro h <;> linarith
      simp [S, indicator, hx, hy]
    rw [hi, integral_indicator_one measurableSet_Iic, ← cdf_eq_real, ← hv,
      ← cdf_gaussianReal_eq_std _ _ hv', cdf_eq_real, measureReal_def,
      gaussianReal_apply_eq_integral _ hv', ENNReal.toReal_ofReal (by
        exact setIntegral_nonneg measurableSet_Iic fun _ _ => gaussianPDFReal_nonneg ..)]
    simp
  · simp [indicator, S, hx]

private def z (R a b : ℝ) := (Q b - R * Q a) / √(1 - R ^ 2)

private def slopeX (R a b : ℝ) := Φ (z R a b)

private lemma slopes (hR : R ∈ Ioo (0 : ℝ) 1) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => quadrant R t b) (slopeX R a b) a ∧
    HasDerivAt (quadrant R a) (slopeX R b a) b := by
  rw [show quadrant R = _ from funext fun x => funext (quadrant_eq hR x)]
  exact gaussian_quadrant_slopes ⟨R, by linarith [hR.1], hR.2⟩ a ha b hb

-- Up to the correlation factor, `diag` and `mixed` are the second partials.
private def diag (R a b : ℝ) := φ (z R a b) / √(1 - R ^ 2) / φ (Q a)

private def mixed (R a b : ℝ) := φ (z R a b) / √(1 - R ^ 2) / φ (Q b)

private lemma deriv_slopeX {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    HasDerivAt (fun t => slopeX R t b) (-(R * diag R a b)) a := by
  have h := (hasDerivAt_stdNormal_cdf _).comp a
    ((((Q_deriv ha).const_mul R).const_sub (Q b)).div_const √(1 - R ^ 2))
  convert h using 1
  · rfl
  unfold diag z
  ring

private lemma deriv_slopeY (a : ℝ) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (slopeX R a) (mixed R a b) b := by
  have h := (hasDerivAt_stdNormal_cdf _).comp b
    (((Q_deriv hb).sub_const (R * Q a)).div_const √(1 - R ^ 2))
  convert h using 1
  · rfl
  unfold mixed z
  ring

private lemma mixed_sq (hR : R ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    mixed R a b ^ 2 = diag R a b * diag R b a := by
  have hp : φ (z R a b) * φ (Q a) = φ (z R b a) * φ (Q b) := by
    simp only [φ, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (√(2 * π))⁻¹, ← exp_add, ← exp_add]
    congr 2
    simp only [z, div_pow, sq_sqrt (variance_pos hR).le]
    field_simp [(variance_pos hR).ne']
    ring
  unfold mixed diag
  field_simp [(density_pos (Q a)).ne', (density_pos (Q b)).ne',
    (sqrt_pos.mpr (variance_pos hR)).ne']
  linear_combination φ (z R a b) * hp

-- A one-variable tangent bound retaining the curvature term.
private lemma quadratic_bound {D : Set ℝ} (hD : Convex ℝ D) {f g d : ℝ → ℝ} {A x y : ℝ}
    (hf : ∀ t ∈ D, HasDerivAt f (g t) t) (hg : ∀ t ∈ D, HasDerivAt g (d t) t)
    (hd : ∀ t ∈ D, d t ≤ -A) (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤ f x + g x * (y - x) - A * (y - x) ^ 2 / 2 := by
  let F t := f t + A * t ^ 2 / 2
  let G t := g t + A * t
  have hF (t) (ht : t ∈ D) : HasDerivAt F (G t) t := by
    convert (hf t ht).add ((((hasDerivAt_id' t).pow 2).const_mul A).div_const 2) using 1
    simp [G]
    ring
  have hG (t) (ht : t ∈ D) : HasDerivAt G (d t + A) t := by
    simpa only [G, Pi.add_def, mul_one] using (hg t ht).add ((hasDerivAt_id' t).const_mul A)
  have hc : ConcaveOn ℝ D F := concaveOn_of_hasDerivWithinAt2_nonpos hD
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hF t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (hG t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => by linarith [hd t (interior_subset ht)])
  rcases lt_trichotomy x y with h | rfl | h
  · have H := hc.slope_le_of_hasDerivAt hx hy h (hF x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at H
    dsimp [F, G] at H
    linarith
  · simp
  · have H := hc.le_slope_of_hasDerivAt hy hx h (hF x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at H
    dsimp [F, G] at H
    linarith

private def good (R r A B C : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧
    A < R * diag R p.1 p.2 ∧ B < R * diag R p.2 p.1 ∧ |mixed R p.1 p.2| < C ∧
    ∀ u v : ℝ, 2 * r * C * |u| * |v| ≤ A * u ^ 2 + B * v ^ 2}

-- The factor `r < R` creates room to use the same bounds on a whole neighbourhood.
private lemma good_nhds (hr : 0 < r) (hlt : r < R) (hR : R ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ A B C, good R r A B C ∈ 𝓝 (a, b) := by
  obtain ⟨k, hrk, hkR⟩ := exists_between hlt
  have hk := hr.trans hrk
  let A := k * diag R a b
  let B := k * diag R b a
  let C := k * mixed R a b / r
  have hs := sqrt_pos.mpr (variance_pos hR)
  have hd (x y : ℝ) : 0 < diag R x y :=
    div_pos (div_pos (density_pos _) hs) (density_pos _)
  have hm : 0 < mixed R a b := div_pos (div_pos (density_pos _) hs) (density_pos _)
  have hA : 0 < A := mul_pos hk (hd a b)
  have hC : |mixed R a b| < C := by
    rw [abs_of_pos hm]
    exact (lt_div_iff₀ hr).mpr (by nlinarith)
  have hsq : (r * C) ^ 2 = A * B := by
    dsimp only [A, B, C]
    rw [mul_div_cancel₀ _ hr.ne', mul_pow, mixed_sq hR]
    ring
  have bound (u v : ℝ) : 2 * r * C * |u| * |v| ≤ A * u ^ 2 + B * v ^ 2 := by
    apply le_of_mul_le_mul_left _ hA
    have h := sq_nonneg (A * |u| - (r * C) * |v|)
    rw [sub_sq, mul_pow A, mul_pow (r * C), sq_abs, sq_abs, hsq] at h
    linarith only [h]
  have hφ : Continuous φ := by unfold φ gaussianPDFReal; fun_prop
  have ca : ContinuousAt (fun p : ℝ × ℝ => Q p.1) (a, b) :=
    ContinuousAt.comp (g := Q) (f := Prod.fst) (x := (a, b))
      (Q_deriv ha).continuousAt continuousAt_fst
  have cb : ContinuousAt (fun p : ℝ × ℝ => Q p.2) (a, b) :=
    ContinuousAt.comp (g := Q) (f := Prod.snd) (x := (a, b))
      (Q_deriv hb).continuousAt continuousAt_snd
  have cz : ContinuousAt (fun p : ℝ × ℝ => φ (z R p.1 p.2)) (a, b) :=
    hφ.continuousAt.comp ((cb.sub (ca.const_mul R)).div_const _)
  have cw : ContinuousAt (fun p : ℝ × ℝ => φ (z R p.2 p.1)) (a, b) :=
    hφ.continuousAt.comp ((ca.sub (cb.const_mul R)).div_const _)
  have cA : ContinuousAt (fun p : ℝ × ℝ => R * diag R p.1 p.2) (a, b) :=
    ((cz.div_const _).div (hφ.continuousAt.comp ca) (density_pos _).ne').const_mul _
  have cB : ContinuousAt (fun p : ℝ × ℝ => R * diag R p.2 p.1) (a, b) :=
    ((cw.div_const _).div (hφ.continuousAt.comp cb) (density_pos _).ne').const_mul _
  have cC : ContinuousAt (fun p : ℝ × ℝ => |mixed R p.1 p.2|) (a, b) :=
    ((cz.div_const _).div (hφ.continuousAt.comp cb) (density_pos _).ne').abs
  refine ⟨A, B, C, ?_⟩
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show (a, b) ∈
    Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from ⟨ha, hb⟩),
    cA.eventually (lt_mem_nhds (mul_lt_mul_of_pos_right hkR (hd a b))),
    cB.eventually (lt_mem_nhds (mul_lt_mul_of_pos_right hkR (hd b a))),
    cC.eventually (gt_mem_nhds hC)] with p hp h₁ h₂ h₃
  exact ⟨hp.1, hp.2, h₁, h₂, h₃, bound⟩

-- The entries are ordered as (++), (+-), (-+), (--).
private def mix4 (r p q s t : ℝ) := (1 + r) / 4 * (p + t) + (1 - r) / 4 * (q + s)

private lemma mix4_mono (hr : r ∈ Ioo (0 : ℝ) 1) {p q s t p' q' s' t' : ℝ}
    (hp : p ≤ p') (hq : q ≤ q') (hs : s ≤ s') (ht : t ≤ t') :
    mix4 r p q s t ≤ mix4 r p' q' s' t' := by
  unfold mix4
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hp ht) (by linarith [hr.1]))
    (mul_le_mul_of_nonneg_left (add_le_add hq hs) (by linarith [hr.2]))

private def step (R r a b u v : ℝ) :=
  mix4 r (quadrant R (a + u) (b + v)) (quadrant R (a + u) (b - v))
    (quadrant R (a - u) (b + v)) (quadrant R (a - u) (b - v))

private lemma step_le (hR : R ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    {a b u v δ A B C : ℝ} (hu : |u| < δ) (hv : |v| < δ)
    (h : Metric.ball (a, b) δ ⊆ good R r A B C) : step R r a b u v ≤ quadrant R a b := by
  have hδ := (abs_nonneg u).trans_lt hu
  have mem (x w : ℝ) (hw : |w| < δ) : x + w ∈ Metric.ball x δ ∧ x - w ∈ Metric.ball x δ := by
    simp [Metric.mem_ball, hw]
  obtain ⟨hxu, hxu'⟩ := mem a u hu
  obtain ⟨hyv, hyv'⟩ := mem b v hv
  have hx := Metric.mem_ball_self (x := a) hδ
  have hy := Metric.mem_ball_self (x := b) hδ
  have H {x y : ℝ} (hx' : x ∈ Metric.ball a δ) (hy' : y ∈ Metric.ball b δ) :
      (x, y) ∈ good R r A B C := by
    apply h
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hx' hy'
  have X {x y : ℝ} (tx : x ∈ Metric.ball a δ) (ty : y ∈ Metric.ball b δ) :
      quadrant R x y ≤ quadrant R a y + slopeX R a y * (x - a) - A * (x - a) ^ 2 / 2 :=
    quadratic_bound (convex_ball a δ) (f := fun t => quadrant R t y) (g := fun t => slopeX R t y)
      (d := fun t => -(R * diag R t y))
      (fun _ ht => (slopes hR (H ht ty).1 (H ht ty).2.1).1)
      (fun _ ht => deriv_slopeX (H ht ty).1 y)
      (fun _ ht => neg_le_neg (H ht ty).2.2.1.le) hx tx
  have Y {y : ℝ} (ty : y ∈ Metric.ball b δ) :
      quadrant R a y ≤ quadrant R a b + slopeX R b a * (y - b) - B * (y - b) ^ 2 / 2 :=
    quadratic_bound (convex_ball b δ) (g := fun t => slopeX R t a)
      (d := fun t => -(R * diag R t a))
      (fun _ ht => (slopes hR (H hx ht).1 (H hx ht).2.1).2)
      (fun _ ht => deriv_slopeX (H hx ht).2.1 a)
      (fun _ ht => neg_le_neg (H hx ht).2.2.2.1.le) hy ty
  have L := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := slopeX R a)
    (f' := mixed R a) (C := C)
    (fun _ ht => (deriv_slopeY a (H hx ht).2.1).hasDerivWithinAt)
    (fun _ ht => by rw [Real.norm_eq_abs]; exact (H hx ht).2.2.2.2.1.le)
    (convex_ball b δ) hyv' hyv
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show b + v - (b - v) = 2 * v by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at L
  have cross : r * u * (slopeX R a (b + v) - slopeX R a (b - v)) ≤ A * u ^ 2 + B * v ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hr.1]
    refine (mul_le_mul_of_nonneg_left L (mul_nonneg hr.1.le (abs_nonneg u))).trans ?_
    linarith only [(H hx hy).2.2.2.2.2 u v]
  refine (mix4_mono hr (X hxu hyv) (X hxu hyv') (X hxu' hyv) (X hxu' hyv')).trans ?_
  unfold mix4
  linarith only [Y hyv, Y hyv', cross]

private lemma step_uniform (hr : r ∈ Ioo (0 : ℝ) 1) (hlt : r < R) (hR : R ∈ Ioo (0 : ℝ) 1)
    {l t : ℝ} (hl : 0 < l) (ht : t < 1) {q : ℝ} (hq : 0 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Icc l t, ∀ b ∈ Icc l t, ∀ u v : ℝ,
      step R r a b u v ≤ quadrant R a b + K * (|u| ^ q + |v| ^ q) := by
  let U (p : ℝ × ℝ × ℝ) := interior (good R r p.1 p.2.1 p.2.2)
  have cov : Icc l t ×ˢ Icc l t ⊆ ⋃ p, U p := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have sub : Icc l t ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo hl ht
    obtain ⟨A, B, C, h⟩ := good_nhds hr.1 hlt hR (sub ha) (sub hb)
    exact mem_iUnion.mpr ⟨(A, B, C), mem_interior_iff_mem_nhds.mpr h⟩
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc.prod isCompact_Icc)
    (fun _ => isOpen_interior) cov
  refine ⟨(δ ^ q)⁻¹, by positivity, ?_⟩
  intro a ha b hb u v
  obtain ⟨p, hp⟩ := h (a, b) ⟨ha, hb⟩
  by_cases small : |u| < δ ∧ |v| < δ
  · exact (step_le hR hr small.1 small.2 (hp.trans interior_subset)).trans
      (le_add_of_nonneg_right (by positivity))
  have large : δ ^ q ≤ |u| ^ q + |v| ^ q := by
    rcases not_and_or.mp small with hu | hv
    · exact (Real.rpow_le_rpow hδ.le (not_lt.mp hu) hq.le).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow hδ.le (not_lt.mp hv) hq.le).trans
        (le_add_of_nonneg_left (by positivity))
  have bound (x y : ℝ) : quadrant R x y ≤ 1 := measureReal_le_one
  have hs : step R r a b u v ≤ 1 := by
    refine (mix4_mono hr (bound _ _) (bound _ _) (bound _ _) (bound _ _)).trans ?_
    unfold mix4
    exact le_of_eq (by ring)
  refine hs.trans (le_add_of_nonneg_of_le (show 0 ≤ quadrant R a b from measureReal_nonneg) ?_)
  simpa [inv_mul_cancel₀ (show δ ^ q ≠ 0 by positivity)] using
    mul_le_mul_of_nonneg_left large (show 0 ≤ (δ ^ q)⁻¹ by positivity)

open StatMech.Probability

variable {n : ℕ} {s : ℝ}

-- `avg` removes the first bit. Its lost second moment is exactly the first influence.
private def avg (f : BoolCube (n + 1) → ℝ) (x : BoolCube n) :=
  (f (Fin.cons true x) + f (Fin.cons false x)) / 2

private def diff (f : BoolCube (n + 1) → ℝ) (x : BoolCube n) :=
  (f (Fin.cons true x) - f (Fin.cons false x)) / 2

private lemma expect_avg (f : BoolCube (n + 1) → ℝ) : (𝔼 x, avg f x) = 𝔼 x, f x := by
  have h := bnt_uexp_cons_split f
  simp only [bnt_uexp_eq_expect, Fintype.sum_bool] at h
  rw [h, ← Finset.expect_add_distrib, Finset.expect_div]
  rfl

private lemma energy (f : BoolCube (n + 1) → ℝ) :
    (𝔼 x, avg f x ^ 2) + (𝔼 x, diff f x ^ 2) = 𝔼 x, f x ^ 2 := by
  rw [← Finset.expect_add_distrib, ← expect_avg (fun x => f x ^ 2)]
  refine Finset.expect_congr rfl fun x _ => ?_
  unfold avg diff
  ring

private lemma expect_diff_sq (f : BoolCube (n + 1) → ℝ) :
    (𝔼 x, diff f x ^ 2) = boolInfluence f 0 := by
  rw [boolInfluence, ← expect_avg]
  refine Finset.expect_congr rfl fun x _ => ?_
  simp only [avg, diff, flipCoord, Fin.cons_zero, Fin.update_cons_zero, Bool.not_true,
    Bool.not_false]
  ring

private lemma influence_avg_le (f : BoolCube (n + 1) → ℝ) (i : Fin n) :
    boolInfluence (avg f) i ≤ boolInfluence f i.succ := by
  rw [boolInfluence, boolInfluence, ← expect_avg (n := n)]
  refine Finset.expect_le_expect fun x _ => ?_
  simp only [avg, flipCoord, Fin.cons_succ, ← Fin.cons_update]
  let d (b : Bool) := f (Fin.cons b x) - f (Fin.cons b (flipCoord x i))
  have h := sq_nonneg (d true - d false)
  dsimp [d, flipCoord] at h
  linarith only [h]

private lemma noise_add (s : ℝ) (f g : BoolCube n → ℝ) (x : BoolCube n) :
    boolNoiseOp s (fun y => f y + g y) x = boolNoiseOp s f x + boolNoiseOp s g x := by
  simp only [boolNoiseOp, mul_add, Finset.sum_add_distrib]

private lemma noise_sub (s : ℝ) (f g : BoolCube n → ℝ) (x : BoolCube n) :
    boolNoiseOp s (fun y => f y - g y) x = boolNoiseOp s f x - boolNoiseOp s g x := by
  simp only [boolNoiseOp, mul_sub, Finset.sum_sub_distrib]

private lemma noise_mul (s c : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) :
    boolNoiseOp s (fun y => c * f y) x = c * boolNoiseOp s f x := by
  simp only [boolNoiseOp, Finset.mul_sum, mul_left_comm c]

private lemma noise_mono (hs : s ∈ Ioo (0 : ℝ) 1) {f g : BoolCube n → ℝ}
    (h : ∀ x, f x ≤ g x) (x : BoolCube n) : boolNoiseOp s f x ≤ boolNoiseOp s g x := by
  have H := boolNoiseOp_nonneg (ρ := s) (by rw [abs_of_pos hs.1]; exact hs.2.le)
    (f := fun x => g x - f x) (fun x => sub_nonneg.mpr (h x)) x
  rwa [noise_sub, sub_nonneg] at H

private lemma noise_range (hs : s ∈ Ioo (0 : ℝ) 1) {f : BoolCube n → ℝ} {l t : ℝ}
    (hf : ∀ x, f x ∈ Icc l t) (x : BoolCube n) : boolNoiseOp s f x ∈ Icc l t := by
  constructor
  · simpa using noise_mono hs (f := fun _ => l) (g := f) (fun y => (hf y).1) x
  · simpa using noise_mono hs (f := f) (g := fun _ => t) (fun y => (hf y).2) x

private lemma noise_split (s : ℝ) (f : BoolCube (n + 1) → ℝ) (x : BoolCube n) :
    boolNoiseOp s f (Fin.cons true x) = boolNoiseOp s (avg f) x + s * boolNoiseOp s (diff f) x ∧
    boolNoiseOp s f (Fin.cons false x) =
      boolNoiseOp s (avg f) x - s * boolNoiseOp s (diff f) x := by
  have hp := bnt_noiseOp_cons_true s f x
  have hn := bnt_noiseOp_cons_false s f x
  simp only [bnt_noiseOp_eq_boolNoiseOp] at hp hn
  rw [hp, hn]
  unfold avg diff
  simp only [div_eq_inv_mul, noise_mul, noise_add, noise_sub]
  constructor <;> ring

-- Average over two correlated points without changing the probability space of the cube API.
private def pair (r : ℝ) (F : BoolCube n → BoolCube n → ℝ) := 𝔼 x, boolNoiseOp r (F x) x

private lemma pair_mono (hr : r ∈ Ioo (0 : ℝ) 1) {F G : BoolCube n → BoolCube n → ℝ}
    (h : ∀ x y, F x y ≤ G x y) : pair r F ≤ pair r G :=
  Finset.expect_le_expect fun x _ => noise_mono hr (h x) x

private lemma pair_add_error (r K : ℝ) (F : BoolCube n → BoolCube n → ℝ) (g : BoolCube n → ℝ) :
    pair r (fun x y => F x y + K * (g x + g y)) = pair r F + 2 * K * (𝔼 x, g x) := by
  simp only [pair, noise_add, noise_mul, boolNoiseOp_const, Finset.expect_add_distrib,
    ← Finset.mul_expect, expect_boolNoiseOp]
  ring

private lemma pair_split (r : ℝ) (F : BoolCube (n + 1) → BoolCube (n + 1) → ℝ) :
    pair r F = pair r (fun x y => mix4 r
      (F (Fin.cons true x) (Fin.cons true y)) (F (Fin.cons true x) (Fin.cons false y))
      (F (Fin.cons false x) (Fin.cons true y)) (F (Fin.cons false x) (Fin.cons false y))) := by
  unfold pair
  rw [← expect_avg (n := n)]
  refine Finset.expect_congr rfl fun x _ => ?_
  have h := bnt_noiseOp_cons_true r (F (Fin.cons true x)) x
  have k := bnt_noiseOp_cons_false r (F (Fin.cons false x)) x
  simp only [bnt_noiseOp_eq_boolNoiseOp] at h k
  simp only [avg, h, k, mix4, noise_add, noise_mul]
  ring

private lemma quadrant_split (R r s : ℝ) (f : BoolCube (n + 1) → ℝ) :
    pair r (fun x y => quadrant R (boolNoiseOp s f x) (boolNoiseOp s f y)) =
      pair r (fun x y => step R r (boolNoiseOp s (avg f) x) (boolNoiseOp s (avg f) y)
        (s * boolNoiseOp s (diff f) x) (s * boolNoiseOp s (diff f) y)) := by
  rw [pair_split]
  simp only [step, (noise_split s f _).1, (noise_split s f _).2]

variable {η q l t K : ℝ}

-- Hypercontractivity gives a gain of a power of the maximum coordinate norm.
private lemma increment_bound (hs : s ∈ Ioo (0 : ℝ) 1) (hq : 2 < q)
    (hsq : s ≤ √((2 - 1) / (q - 1))) (hη : 0 < η) (g : BoolCube n → ℝ)
    (hg : (𝔼 x, g x ^ 2) ≤ η ^ 2) :
    (𝔼 x, |s * boolNoiseOp s g x| ^ q) ≤ η ^ (q - 2) * (𝔼 x, g x ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hnorm : bnt_qnorm 2 g ≤ η := by
    rwa [← sq_le_sq₀ (bnt_qnorm_nonneg ..) hη.le, bnt_qnorm_two_sq]
  have hc := hypercontractivity_theorem g (by norm_num : (1 : ℝ) ≤ 2) hq.le hs.1.le hsq
  calc
    _ ≤ 𝔼 x, |boolNoiseOp s g x| ^ q := by
      refine Finset.expect_le_expect fun x _ => Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
      rw [abs_mul, abs_of_pos hs.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hs.2.le
    _ = bnt_qnorm q (boolNoiseOp s g) ^ q := by
      rw [bnt_qnorm_rpow_self hq0.ne', bnt_qnormPow, bnt_uexp_eq_expect]
    _ ≤ bnt_qnorm 2 g ^ q := Real.rpow_le_rpow (bnt_qnorm_nonneg ..) hc hq0.le
    _ = bnt_qnorm 2 g ^ (q - 2) * (𝔼 x, g x ^ 2) := by
      rw [← bnt_qnorm_two_sq, ← Real.rpow_two,
        ← Real.rpow_add_of_nonneg (bnt_qnorm_nonneg ..) (sub_nonneg.mpr hq.le) zero_le_two,
        sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (bnt_qnorm_nonneg ..) hnorm (sub_nonneg.mpr hq.le))
      (Finset.expect_nonneg fun _ _ => sq_nonneg _)

-- Apply the one-bit comparison recursively to successive averages, not to restrictions:
-- the remaining influences cannot increase and the error budget drops by `energy`.
private lemma comparison (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hq : 2 < q) (hsq : s ≤ √((2 - 1) / (q - 1))) (hη : 0 < η) (hK : 0 < K)
    (hstep : ∀ a ∈ Icc l t, ∀ b ∈ Icc l t, ∀ u v : ℝ,
      step R r a b u v ≤ quadrant R a b + K * (|u| ^ q + |v| ^ q))
    (f : BoolCube n → ℝ) (hf : ∀ x, f x ∈ Icc l t) (hi : ∀ i, boolInfluence f i ≤ η ^ 2) :
    pair r (fun x y => quadrant R (boolNoiseOp s f x) (boolNoiseOp s f y)) ≤
      quadrant R (𝔼 x, f x) (𝔼 x, f x) + 2 * K * η ^ (q - 2) * (𝔼 x, f x ^ 2) := by
  induction n with
  | zero =>
    have he : boolNoiseOp s f = fun _ => 𝔼 x, f x := by
      rw [← boolNoiseOp_zero, ← bnt_noiseOp_eq_boolNoiseOp, ← bnt_noiseOp_eq_boolNoiseOp,
        bnt_noiseOp_fin_zero, bnt_noiseOp_fin_zero]
    rw [he]
    simp only [pair, boolNoiseOp_const, Fintype.expect_const]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Finset.expect_nonneg fun _ _ => sq_nonneg _))
  | succ n ih =>
    have ha (x) : avg f x ∈ Icc l t := by
      obtain ⟨hp, hp'⟩ := hf (Fin.cons true x)
      obtain ⟨hm, hm'⟩ := hf (Fin.cons false x)
      unfold avg
      constructor <;> linarith
    have hna := noise_range hs ha
    have hrec := ih (avg f) ha (fun i => (influence_avg_le f i).trans (hi _))
    rw [expect_avg] at hrec
    have hd := increment_bound hs hq hsq hη (diff f) ((expect_diff_sq f).trans_le (hi _))
    rw [quadrant_split]
    refine (pair_mono hr (fun x y => hstep _ (hna x) _ (hna y)
      (s * boolNoiseOp s (diff f) x) (s * boolNoiseOp s (diff f) y))).trans ?_
    rw [pair_add_error r K _ (fun x => |s * boolNoiseOp s (diff f) x| ^ q), ← energy f]
    refine (add_le_add hrec (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * K))).trans ?_
    exact le_of_eq (by ring)

-- Smoothing both inputs changes the correlation from `r` to `r * s²`.
private lemma stab_smooth (r s : ℝ) (f : BoolCube n → ℝ) :
    boolNoiseStab r (boolNoiseOp s f) = boolNoiseStab (r * s ^ 2) f := by
  rw [boolNoiseStab, expect_boolNoiseOp_mul_comm, boolNoiseOp_boolNoiseOp,
    boolNoiseOp_boolNoiseOp, show s * r * s = r * s ^ 2 by ring]
  rfl

private lemma stab_le_pair (hr : r ∈ Ioo (0 : ℝ) 1) (hR : R ∈ Ioo (0 : ℝ) 1)
    (g : BoolCube n → ℝ) (hg : ∀ x, g x ∈ Ioo (0 : ℝ) 1) :
    boolNoiseStab r g ≤ pair r (fun x y => quadrant R (g x) (g y)) := by
  have h := pair_mono hr (fun x y => mul_le_quadrant hR (hg x) (hg y))
  simpa only [pair, noise_mul, boolNoiseStab] using h

private lemma stab_affine (ρ c : ℝ) (f : BoolCube n → ℝ) (hmean : 𝔼 x, f x = 0) :
    boolNoiseStab ρ (fun x => 1 / 2 + c * f x) = 1 / 4 + c ^ 2 * boolNoiseStab ρ f := by
  have expand (x : BoolCube n) : (1 / 2 + c * f x) * (1 / 2 + c * boolNoiseOp ρ f x) =
      1 / 4 + c / 2 * (f x + boolNoiseOp ρ f x) + c ^ 2 * (f x * boolNoiseOp ρ f x) := by ring
  simp only [boolNoiseStab, noise_add, noise_mul, boolNoiseOp_const, expand,
    Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const, expect_boolNoiseOp,
    hmean, add_zero, mul_zero]

private lemma influence_affine_le {c : ℝ} (hc : |c| ≤ 1) (f : BoolCube n → ℝ) (i : Fin n) :
    boolInfluence (fun x => 1 / 2 + c * f x) i ≤ boolInfluence f i := by
  unfold boolInfluence
  refine Finset.expect_le_expect fun x _ => ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_div_assoc, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr hc)

private lemma second_moment_le (f : BoolCube n → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (𝔼 x, f x ^ 2) ≤ 1 :=
  Finset.expect_le Finset.univ_nonempty fun x _ => (sq_le_one_iff_abs_le_one _).mpr (hf x)

-- Move into the interior of the unit square before applying the uniform estimate.
private lemma interior_bound {ρ c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hR : R ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hρ : r * s ^ 2 = ρ) (hq : 2 < q) (hsq : s ≤ √((2 - 1) / (q - 1)))
    (hη : 0 < η) (hK : 0 < K)
    (hstep : ∀ a ∈ Icc ((1 - c) / 2) ((1 + c) / 2), ∀ b ∈ Icc ((1 - c) / 2) ((1 + c) / 2),
      ∀ u v : ℝ, step R r a b u v ≤ quadrant R a b + K * (|u| ^ q + |v| ^ q))
    (f : BoolCube n → ℝ) (hf : ∀ x, |f x| ≤ 1) (hmean : 𝔼 x, f x = 0)
    (hi : ∀ i, boolInfluence f i ≤ η ^ 2) :
    c ^ 2 * boolNoiseStab ρ f ≤ 2 / π * arcsin R + 8 * K * η ^ (q - 2) := by
  let g (x) := 1 / 2 + c / 2 * f x
  have hg (x) : g x ∈ Icc ((1 - c) / 2) ((1 + c) / 2) := by
    have hb := abs_le.mp (hf x)
    unfold g
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb.1 hc.1.le,
      mul_le_mul_of_nonneg_left hb.2 hc.1.le]
  have hsub : Icc ((1 - c) / 2) ((1 + c) / 2) ⊆ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (by linarith [hc.2]) (by linarith [hc.2])
  have hgi (i) : boolInfluence g i ≤ η ^ 2 :=
    (influence_affine_le (c := c / 2) (by rw [abs_le]; constructor <;> linarith [hc.1, hc.2])
      f i).trans (hi i)
  have hgm : (𝔼 x, g x) = 1 / 2 := by
    simp only [g, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, hmean,
      mul_zero, add_zero]
  have hg2 := second_moment_le g fun x => by
    obtain ⟨h, h'⟩ := hsub (hg x)
    rw [abs_of_pos h]
    exact h'.le
  have bound := (stab_le_pair hr hR (boolNoiseOp s g) (fun x => hsub (noise_range hs hg x))).trans
    (comparison hr hs hq hsq hη hK hstep g hg hgi)
  rw [stab_smooth, hρ, hgm, quadrant_half hR] at bound
  have b := bound.trans (add_le_add le_rfl
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * K * η ^ (q - 2)) hg2))
  rw [show boolNoiseStab ρ g = _ from stab_affine ρ (c / 2) f hmean] at b
  rw [show 2 / π * arcsin R = 4 * (arcsin R / (2 * π)) by ring]
  linarith only [b]

private lemma smoothing {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < r) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ q : ℝ, 2 < q ∧ r * s ^ 2 = ρ ∧ s ≤ √((2 - 1) / (q - 1)) := by
  have hr0 := hρ.trans hr
  let s := √(ρ / r)
  have hs : 0 < s := sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = ρ / r := sq_sqrt (by positivity)
  have hs1 : s ^ 2 < 1 := hsq.trans_lt ((div_lt_one hr0).mpr hr)
  refine ⟨s, ⟨hs, by nlinarith⟩, 1 + r / ρ, ?_, ?_, ?_⟩
  · linarith [(one_lt_div hρ).mpr hr]
  · rw [hsq, mul_div_cancel₀ _ hr0.ne']
  · apply Real.le_sqrt_of_sq_le
    rw [hsq, add_sub_cancel_left, show (2 : ℝ) - 1 = 1 by norm_num, one_div, inv_div]

end

end Majority

open Majority Real Set Filter
open scoped Topology

/-- **Majority Is Stablest.** Fix $0 < \rho < 1$. For every $\varepsilon > 0$ there is a
$\tau > 0$ that works in every dimension $n \ge 0$. Let $X$ be uniform on $\{-1,1\}^n$ and
$X^{\oplus i}$ the result of flipping its $i$th sign. If $f : \{-1,1\}^n \to [-1,1]$ has
$\mathbb E[f(X)]=0$ and each coordinate satisfies
$\mathrm{Inf}_i[f] = \mathbb E[((f(X)-f(X^{\oplus i}))/2)^2] \le \tau$, then

$$\mathrm{Stab}_\rho[f] = \mathbb E[f(X) f(Y)] \le \frac{2}{\pi}\arcsin\rho + \varepsilon.$$

Here $Y$ is obtained from $X$ by independently flipping each sign with probability
$(1-\rho)/2$. For $n=0$ the influence condition is empty and the mean forces $f=0$.

Sources:
- [E. Mossel, R. O'Donnell and K. Oleszkiewicz, *Noise stability of functions with low influences:
  invariance and optimality*, Ann. of Math. 171 (2010), 295–341
  (Theorem 4.4, more general form)][mossel2010noise] (not read; unverified).
- [R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (Section 5.2, Majority Is Stablest Theorem with error o_τ(1); Chapter 11, proof;
  Theorem 2.45, odd-majority limit 1 − (2/π) arccos ρ)][odonnell2021boolean]
  (not read; unverified). -/
theorem majority_is_stablest {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) (f : BoolCube n → ℝ), (∀ x, |f x| ≤ 1) →
      𝔼 x, f x = 0 → (∀ i, boolInfluence f i ≤ τ) →
        boolNoiseStab ρ f ≤ 2 / Real.pi * Real.arcsin ρ + ε := by
  -- Split the error between the raised correlation, the interior rescaling and large steps.
  have hRlim : ∀ᶠ R in 𝓝 ρ, 2 / π * arcsin R < 2 / π * arcsin ρ + ε / 3 :=
    (continuous_arcsin.continuousAt.const_mul (2 / π)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨R, hρR, hR1, hRε⟩ := ((frequently_gt_nhds ρ).and_eventually
    ((gt_mem_nhds hρ1).and hRlim)).exists
  have hR : R ∈ Ioo (0 : ℝ) 1 := ⟨hρ0.trans hρR, hR1⟩
  obtain ⟨r, hρr, hrR⟩ := exists_between hρR
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hρ0.trans hρr, hrR.trans hR1⟩
  obtain ⟨s, hs, q, hq, hρ, hsq⟩ := smoothing hρ0 hρr
  have hclim : ∀ᶠ c in 𝓝 (1 : ℝ), 1 - c ^ 2 < ε / 3 := by
    have h : Continuous (fun c : ℝ => 1 - c ^ 2) := by fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds (by simp only [one_pow, sub_self]; positivity))
  obtain ⟨c, hc1, hc0, hcε⟩ := ((frequently_lt_nhds (1 : ℝ)).and_eventually
    ((lt_mem_nhds zero_lt_one).and hclim)).exists
  obtain ⟨K, hK, hstep⟩ := step_uniform hr hrR hR (l := (1 - c) / 2) (t := (1 + c) / 2)
    (by linarith) (by linarith) (by linarith : 0 < q)
  have hηlim : ∀ᶠ η in 𝓝 (0 : ℝ), 8 * K * η ^ (q - 2) < ε / 3 := by
    have h := Real.continuousAt_rpow_const 0 (q - 2) (Or.inr (by linarith))
    refine (h.const_mul (8 * K)).eventually (gt_mem_nhds ?_)
    simp only [Real.zero_rpow (sub_pos.mpr hq).ne', mul_zero]
    positivity
  obtain ⟨η, hη, hηε⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually hηlim).exists
  refine ⟨η ^ 2, sq_pos_of_pos hη, ?_⟩
  intro n f hf hmean hi
  have h := interior_bound ⟨hc0, hc1⟩ hr hR hs hρ hq hsq hη hK hstep f hf hmean hi
  have hle := (boolNoiseStab_le_expect_sq (ρ := ρ) (by rw [abs_of_pos hρ0]; exact hρ1.le) f).trans
    (second_moment_le f hf)
  have hc2 : 0 ≤ 1 - c ^ 2 := by nlinarith
  linarith only [h, mul_le_of_le_one_right hc2 hle, hRε, hcε, hηε]

end BooleanCube
