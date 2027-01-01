/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CardyConformalCrossing
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Tests for Cardy's conformal crossing functional

Round discs with four boundary marks are Jordan quads. On them the tests exercise the range of the
crossing functional, its value by Cardy's integral, its invariance under a similarity and under a
rotation that permutes the marks, and the uniqueness of the normalized map. A last test derives
that all half-plane normalizations of a Jordan quad with cross-ratio in `(0, 1)` have the same
cross-ratio.
-/

open Set Metric
open scoped OnePoint
open MathlibExt.Probability.CardyConformalCrossingWanted

namespace MathlibExtTest.Probability.CardyConformalCrossing

/-- A disc whose marks are at the angles `φ < φ + tb < φ + tc < φ + td < φ + 2π` is a Jordan
quad. -/
public theorem isJordanQuad_ball (z : ℂ) {R : ℝ} (hR : 0 < R) (φ : ℝ) {tb tc td : ℝ} (hb : 0 < tb)
    (hc : tb < tc) (hd : tc < td) (h2 : td < 2 * Real.pi) :
    IsJordanQuad (ball z R) (circleMap z R φ) (circleMap z R (φ + tb)) (circleMap z R (φ + tc))
      (circleMap z R (φ + td)) := by
  refine ⟨isOpen_ball, (convex_ball z R).isConnected ⟨z, mem_ball_self hR⟩, isBounded_ball,
    fun t => circleMap z R (φ + t), (continuous_circleMap z R).comp (by fun_prop), fun t => ?_,
    fun s hs t ht hst => ?_, ?_, ⟨z, mem_ball_self hR, fun t => φ + t, by fun_prop,
      fun t _ => ?_, by ring⟩, tb, tc, td, hb, hc, hd, h2, by simp, rfl, rfl, rfl⟩
  · change circleMap z R (φ + (t + 2 * Real.pi)) = circleMap z R (φ + t)
    rw [← add_assoc]
    exact periodic_circleMap z R _
  · have h := eq_of_circleMap_eq hR.ne' (by
      rw [add_sub_add_left_eq_sub, abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]) hst
    linarith
  · have h : range (fun t => circleMap z R (φ + t)) = range (circleMap z R) :=
      (Equiv.addLeft φ).surjective.range_comp (circleMap z R)
    rw [h, range_circleMap, abs_of_pos hR, frontier_ball z hR.ne']
  · have h1 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR, circleMap, zero_add,
      mul_div_cancel_left₀ _ h1]

/-- The similarity `w ↦ z + R exp (iφ) w` is a conformal closure homeomorphism of the unit disc
onto the disc with centre `z` and radius `R`. -/
public theorem isConformalHomeomorph_similarity (z : ℂ) {R : ℝ} (hR : 0 < R) (φ : ℝ) :
    IsConformalHomeomorph (ball 0 1) (ball z R) fun w => z + circleMap 0 R φ * w := by
  have hm : circleMap 0 R φ ≠ 0 := circleMap_ne_center hR.ne'
  have hn : ‖circleMap 0 R φ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR]
  have hinj : Function.Injective fun w => z + circleMap 0 R φ * w := fun x y h =>
    mul_left_cancel₀ hm (add_left_cancel h)
  have hinv : ∀ y, z + circleMap 0 R φ * ((y - z) / circleMap 0 R φ) = y := fun y => by
    rw [mul_div_cancel₀ _ hm, add_sub_cancel]
  have hclosed : BijOn (fun w => z + circleMap 0 R φ * w) (closedBall 0 1) (closedBall z R) := by
    refine ⟨fun w hw => ?_, hinj.injOn, fun y hy => ⟨(y - z) / circleMap 0 R φ, ?_, hinv y⟩⟩
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, hn]
      exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.1 hw)
    · rw [mem_closedBall_zero_iff, norm_div, hn, div_le_one hR]
      exact mem_closedBall_iff_norm.1 hy
  refine ⟨by fun_prop, ⟨fun w hw => ?_, hinj.injOn, fun y hy =>
    ⟨(y - z) / circleMap 0 R φ, ?_, hinv y⟩⟩, by fun_prop, ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, hn]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hw)
  · rw [mem_ball_zero_iff, norm_div, hn, div_lt_one hR]
    exact mem_ball_iff_norm.1 hy
  · rwa [closure_ball 0 one_ne_zero, closure_ball z hR.ne']
  · rw [closure_ball 0 one_ne_zero, closure_ball z hR.ne']
    have hc : Continuous fun y => (y - z) / circleMap 0 R φ := by fun_prop
    refine hc.continuousOn.congr fun y hy => hinj ?_
    exact (Function.invFunOn_eq (hclosed.surjOn hy)).trans (hinv y).symm

/-- The crossing functional of a marked disc does not depend on its centre, its radius or a
rotation of the marks. -/
public theorem cardyCrossing_ball (z : ℂ) {R : ℝ} (hR : 0 < R) (φ : ℝ) {tb tc td : ℝ} (hb : 0 < tb)
    (hc : tb < tc) (hd : tc < td) (h2 : td < 2 * Real.pi) :
    cardyCrossing (ball 0 1) 1 (circleMap 0 1 tb) (circleMap 0 1 tc) (circleMap 0 1 td) =
      cardyCrossing (ball z R) (circleMap z R φ) (circleMap z R (φ + tb))
        (circleMap z R (φ + tc)) (circleMap z R (φ + td)) := by
  have hq := isJordanQuad_ball 0 one_pos 0 hb hc hd h2
  have e0 : circleMap 0 1 0 = 1 := by simp [circleMap]
  rw [zero_add, zero_add, zero_add, e0] at hq
  have hg : ∀ t, z + circleMap 0 R φ * circleMap 0 1 t = circleMap z R (φ + t) := fun t => by
    rw [circleMap_zero_mul, mul_one, circleMap, circleMap, zero_add]
  have hg1 : z + circleMap 0 R φ * 1 = circleMap z R φ := by
    rw [mul_one, circleMap, circleMap, zero_add]
  obtain ⟨-, -, -, -, -, hinv, -, -⟩ := cardyConformalCrossing _ _ _ _ _ hq
  have := hinv (ball z R) (fun w => z + circleMap 0 R φ * w) (by
    simp only [hg, hg1]
    exact isJordanQuad_ball z hR φ hb hc hd h2) (isConformalHomeomorph_similarity z hR φ)
  simpa only [hg, hg1] using this

/-- The unit disc with the marks `1, i, -1, -i` is a Jordan quad. -/
public theorem isJordanQuad_unitDisc :
    IsJordanQuad (ball 0 1) 1 Complex.I (-1) (-Complex.I) := by
  have hpi := Real.pi_pos
  have h := isJordanQuad_ball 0 one_pos 0 (tb := Real.pi / 2) (tc := Real.pi)
    (td := Real.pi + Real.pi / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  simpa [circleMap, add_mul, Complex.exp_add] using h

/-- On the unit disc with the marks `1, i, -1, -i` the crossing functional lies strictly between
`0` and `1`, and it is Cardy's integral at some cross-ratio in `(0, 1)`. -/
public theorem unitDisc_crossing :
    cardyCrossing (ball 0 1) 1 Complex.I (-1) (-Complex.I) ∈ Ioo 0 1 ∧
      ∃ η ∈ Ioo (0 : ℝ) 1,
        cardyCrossing (ball 0 1) 1 Complex.I (-1) (-Complex.I) = cardyIntegral η := by
  obtain ⟨-, -, -, -, h, -, ⟨η, hη, F, hF⟩, hval⟩ :=
    cardyConformalCrossing _ _ _ _ _ isJordanQuad_unitDisc
  exact ⟨h, η, hη, (hval η F hη hF).2⟩

/-- A quarter turn permutes the marks `1, i, -1, -i` cyclically without changing the crossing
functional, and so does passing to the disc of radius `2` about `3`. -/
public theorem unitDisc_crossing_rotate :
    cardyCrossing (ball 0 1) 1 Complex.I (-1) (-Complex.I) =
        cardyCrossing (ball 0 1) Complex.I (-1) (-Complex.I) 1 ∧
      cardyCrossing (ball 0 1) 1 Complex.I (-1) (-Complex.I) =
        cardyCrossing (ball 3 2) 5 (3 + 2 * Complex.I) 1 (3 - 2 * Complex.I) := by
  have hpi := Real.pi_pos
  have key : ∀ (z : ℂ) {R : ℝ}, 0 < R → ∀ φ : ℝ, _ := fun z R hR φ =>
    cardyCrossing_ball z hR φ (tb := Real.pi / 2) (tc := Real.pi) (td := Real.pi + Real.pi / 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have h1 := key 0 one_pos (Real.pi / 2)
  have h2 := key 3 two_pos 0
  constructor
  · simpa [circleMap, add_mul, Complex.exp_add] using h1
  · have e1 : (3 : ℂ) + 2 = 5 := by norm_num
    have e2 : (3 : ℂ) + -2 = 1 := by norm_num
    simpa [circleMap, add_mul, Complex.exp_add, e1, e2, sub_eq_add_neg] using h2

/-- Any normalized map of the marked unit disc takes `-i` into the side from `exp (iπ/3)` to `0`,
at distance `cardyCrossing` from `exp (iπ/3)`. -/
public theorem unitDisc_normalized_apply {ψ : ℂ → ℂ}
    (hψ : IsNormalizedTriangleMap (ball 0 1) 1 Complex.I (-1) ψ) :
    ψ (-Complex.I) ∈ segment ℝ triangleVertex 0 ∧
      ‖ψ (-Complex.I) - triangleVertex‖ =
        cardyCrossing (ball 0 1) 1 Complex.I (-1) (-Complex.I) := by
  obtain ⟨-, huniq, hseg, hval, -⟩ := cardyConformalCrossing _ _ _ _ _ isJordanQuad_unitDisc
  have h := huniq ψ hψ (show -Complex.I ∈ closure (ball (0 : ℂ) 1) by
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, norm_neg, Complex.norm_I])
  rw [h] at hseg hval
  exact ⟨hseg, hval.symm⟩

/-- Any two half-plane normalizations of a Jordan quad with cross-ratios in `(0, 1)` have the same
cross-ratio: Cardy's integrand is positive and integrable, so its integral determines the endpoint.
-/
public theorem crossRatio_unique {D : Set ℂ} {a b c d : ℂ} (hq : IsJordanQuad D a b c d)
    {η₁ η₂ : ℝ} {F₁ F₂ : ℂ → OnePoint ℂ} (h₁ : η₁ ∈ Ioo 0 1) (h₂ : η₂ ∈ Ioo 0 1)
    (hF₁ : IsHalfPlaneNormalization D a b c d η₁ F₁)
    (hF₂ : IsHalfPlaneNormalization D a b c d η₂ F₂) : η₁ = η₂ := by
  obtain ⟨-, -, -, -, -, -, -, hval⟩ := cardyConformalCrossing D a b c d hq
  have hK : 0 < Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2 :=
    div_pos (Real.Gamma_pos_of_pos (by norm_num)) (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) 2)
  have key : ∀ {x y : ℝ} {F G : ℂ → OnePoint ℂ}, x ∈ Ioo 0 1 → y ∈ Ioo 0 1 →
      IsHalfPlaneNormalization D a b c d x F → IsHalfPlaneNormalization D a b c d y G →
      ¬ x < y := by
    intro x y F G hx hy hF hG hxy
    obtain ⟨i1, e1⟩ := hval x F hx hF
    obtain ⟨i2, e2⟩ := hval y G hy hG
    have h := e1.symm.trans e2
    rw [cardyIntegral, cardyIntegral] at h
    have h3 := intervalIntegral.integral_interval_sub_left i2 i1
    rw [mul_left_cancel₀ hK.ne' h, sub_self] at h3
    refine h3.not_lt (intervalIntegral.intervalIntegral_pos_of_pos_on (i1.symm.trans i2)
      (fun u hu => ?_) hxy)
    exact Real.rpow_pos_of_pos (mul_pos (hx.1.trans hu.1) (by linarith [hu.2, hy.2])) _
  exact le_antisymm (not_lt.1 (key h₂ h₁ hF₂ hF₁)) (not_lt.1 (key h₁ h₂ hF₁ hF₂))

end MathlibExtTest.Probability.CardyConformalCrossing
