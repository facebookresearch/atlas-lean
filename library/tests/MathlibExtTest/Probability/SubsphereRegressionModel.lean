/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SubsphereRegressionModel
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Concrete checks of the affine tests and fixed-horizon execution. -/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.SubsphereRegression
open scoped ENNReal RealInnerProductSpace

noncomputable section

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def axis {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1

private theorem norm_axis {d : ℕ} (i : Fin d) : ‖axis i‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

-- The first coordinate line, with center on the j-th axis.
private def horizontal {d : ℕ} [NeZero d] (j : Fin d) (hj : j ≠ 0)
    (a r : ℝ) (hr : 0 < r) (h : a ^ 2 + r ^ 2 = 1) : AffineTest d 1 where
  space := ℝ ∙ axis 0
  dimension := finrank_span_singleton (v := axis (0 : Fin d)) (by
    intro hzero
    have hnorm := norm_axis (0 : Fin d)
    simp [hzero] at hnorm)
  center := a • axis j
  perpendicular := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
      axis, EuclideanSpace.inner_single_left, axis, EuclideanSpace.single, PiLp.single_apply]
    simp [Ne.symm hj]
  radius := r
  radius_pos := hr
  norm_center_sq_add_radius_sq := by simpa [norm_smul, norm_axis, Real.norm_eq_abs, sq_abs] using h

private def centered : AffineTest 2 1 := horizontal 1 (by decide) 0 1 (by norm_num) (by norm_num)
private def shifted : AffineTest 2 1 :=
  horizontal 1 (by decide) (4 / 5) (3 / 5) (by norm_num) (by norm_num)

private def positivePoint {d : ℕ} [NeZero d] (A : AffineTest d 1) (ha : axis 0 ∈ A.space) :
    Metric.sphere (0 : A.space) 1 :=
  ⟨⟨axis 0, ha⟩, mem_sphere_zero_iff_norm.mpr (norm_axis (0 : Fin d))⟩

private def negativePoint {d : ℕ} [NeZero d] (A : AffineTest d 1) (ha : axis 0 ∈ A.space) :
    Metric.sphere (0 : A.space) 1 :=
  ⟨⟨-axis 0, A.space.neg_mem ha⟩, mem_sphere_zero_iff_norm.mpr (by
    change ‖-axis (0 : Fin d)‖ = 1
    rw [norm_neg, norm_axis])⟩

private theorem centered_axis : axis 0 ∈ centered.space := Submodule.mem_span_singleton_self _
private theorem shifted_axis : axis 0 ∈ shifted.space := Submodule.mem_span_singleton_self _

-- The centered test has endpoints (1, 0) and (-1, 0).
example : (centered.point (positivePoint centered centered_axis) : E₂) = axis 0 := by
  rw [AffineTest.coe_point]
  change (0 : ℝ) • axis 1 + (1 : ℝ) • axis 0 = _
  simp

example : (centered.point (negativePoint centered centered_axis) : E₂) = -axis 0 := by
  rw [AffineTest.coe_point]
  change (0 : ℝ) • axis 1 + (1 : ℝ) • -axis 0 = _
  simp

-- This endpoint is (3/5, 4/5): neither discarding the center nor using unit radius works.
example : (shifted.point (positivePoint shifted shifted_axis) : E₂) 0 = 3 / 5 ∧
    (shifted.point (positivePoint shifted shifted_axis) : E₂) 1 = 4 / 5 := by
  rw [AffineTest.coe_point]
  change (((4 / 5 : ℝ) • axis 1 + (3 / 5 : ℝ) • axis 0) : E₂) 0 = 3 / 5 ∧
    (((4 / 5 : ℝ) • axis 1 + (3 / 5 : ℝ) • axis 0) : E₂) 1 = 4 / 5
  simp [axis, EuclideanSpace.single]

-- On a one-dimensional subspace, the ray from 0 to a unit vector has length 1,
-- while the open unit ball has length 2. Hence each direction has half the normalized mass.
private theorem line_volume {d : ℕ} (A : AffineTest d 1) (u : Metric.sphere (0 : A.space) 1) :
    (volume : Measure A.space).toSphere {u} = 1 ∧
      (volume : Measure A.space).toSphere univ = 2 := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hu0 : u.val ≠ 0 := by
    intro h
    simp [h] at hu
  let f : ℝ → A.space := fun t ↦ t • u.val
  have he : MeasurableEmbedding f :=
    (continuous_id.smul continuous_const).measurableEmbedding (smul_left_injective ℝ hu0)
  have hvol : (volume : Measure A.space) = (volume : Measure ℝ).map f := by
    rw [volume_eq_of_finrank_eq_one A.dimension hu0, ← ofReal_norm, hu, ENNReal.ofReal_one,
      one_smul]
  constructor
  · rw [Measure.toSphere_apply' _ (measurableSet_singleton u), A.dimension, Nat.cast_one,
      one_mul, image_singleton, Set.smul_singleton]
    change (volume : Measure A.space) (f '' Ioo 0 1) = 1
    rw [hvol, he.map_apply, preimage_image_eq _ he.injective, Real.volume_Ioo]
    simp
  · have hf : f ⁻¹' Metric.ball 0 1 = Metric.ball (0 : ℝ) 1 := by
      ext t
      simp [f, Metric.mem_ball, dist_zero_right, norm_smul, hu]
    rw [Measure.toSphere_apply_univ, A.dimension, Nat.cast_one, one_mul, hvol, he.map_apply,
      hf, Real.volume_ball]
    norm_num

private theorem line_atom {d : ℕ} (A : AffineTest d 1) (u : Metric.sphere (0 : A.space) 1) :
    A.law {A.point u} = 1 / 2 := by
  have hp : A.point ⁻¹' {A.point u} = {u} := by
    rw [← image_singleton, preimage_image_eq _ A.point_injective]
  obtain ⟨h₁, h₂⟩ := line_volume A u
  rw [A.law_apply (measurableSet_singleton _), hp, h₁, h₂, mul_one, one_div]

private theorem line_atom_off_range {d : ℕ} (A : AffineTest d 1)
    {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hz : z ∉ range A.point) :
    A.law {z} = 0 := by
  rw [A.law_apply (measurableSet_singleton _), preimage_singleton_eq_empty.mpr hz, measure_empty,
    mul_zero]

private theorem line_atom_le_half {d : ℕ} (A : AffineTest d 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : A.law {z} ≤ 1 / 2 := by
  by_cases hz : z ∈ range A.point
  · obtain ⟨u, rfl⟩ := hz
    rw [line_atom A u]
  · rw [line_atom_off_range A hz]
    exact zero_le

-- A one-dimensional test with two distinct points has diameter twice its radius.
private theorem line_point_dist {d : ℕ} (A : AffineTest d 1)
    {u v : Metric.sphere (0 : A.space) 1} (huv : u ≠ v) :
    dist (A.point u) (A.point v) = 2 * A.radius := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hu0 : u.val ≠ 0 := by
    intro h
    simp [h] at hu
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one A.dimension hu0 v.val
  have habs : |c| = 1 := by simpa [← hc, norm_smul, Real.norm_eq_abs, hu] using hv
  have hcneg : c = -1 := by
    rcases le_total c 0 with h | h
    · rw [abs_of_nonpos h] at habs
      linarith
    · rw [abs_of_nonneg h] at habs
      exact (huv (Subtype.ext (by simpa [habs] using hc))).elim
  change dist (A.point u : EuclideanSpace ℝ (Fin d)) (A.point v : EuclideanSpace ℝ (Fin d)) = _
  have hneg : (v.val : EuclideanSpace ℝ (Fin d)) = -(u.val : EuclideanSpace ℝ (Fin d)) := by
    rw [← hc, hcneg, neg_one_smul, Submodule.coe_neg]
  rw [dist_eq_norm, A.coe_point, A.coe_point, hneg, add_sub_add_left_eq_sub, smul_neg,
    sub_neg_eq_add, ← add_smul, ← two_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) A.radius_pos), Submodule.norm_coe, hu, mul_one]

local notation "S₈" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1

private def shifted8 : AffineTest 8 1 :=
  horizontal 1 (by decide) (4 / 5) (3 / 5) (by norm_num) (by norm_num)
private theorem shifted8_axis : axis 0 ∈ shifted8.space := Submodule.mem_span_singleton_self _
private def leftPoint : S₈ := shifted8.point (negativePoint shifted8 shifted8_axis)
private def rightPoint : S₈ := shifted8.point (positivePoint shifted8 shifted8_axis)

private theorem endpoint_dist : dist leftPoint rightPoint = 6 / 5 := by
  have hne : negativePoint shifted8 shifted8_axis ≠ positivePoint shifted8 shifted8_axis := by
    intro h
    have ha := congrArg (fun u : Metric.sphere (0 : shifted8.space) 1 ↦
      (u.val : EuclideanSpace ℝ (Fin 8)) 0) h
    change (-axis (0 : Fin 8)) 0 = axis (0 : Fin 8) 0 at ha
    norm_num [axis, EuclideanSpace.single] at ha
  rw [leftPoint, rightPoint, line_point_dist shifted8 hne]
  change 2 * (3 / 5 : ℝ) = 6 / 5
  norm_num

example : shifted8.law {leftPoint} = 1 / 2 := line_atom _ _
example : shifted8.law {rightPoint} = 1 / 2 := line_atom _ _

private def endpointSet : Set S₈ := {leftPoint} ∪ {rightPoint}
private theorem endpoints_measurable : MeasurableSet endpointSet :=
  (measurableSet_singleton _).union (measurableSet_singleton _)

-- A test hitting both endpoints must have radius 3/5, and the displayed line attains it.
-- Every other test gives the indicator at most half the mass, and its radius is at most 1.
example : radiusWeightedFunctional (d := 8) 1 (endpointSet.indicator (fun _ ↦ 1)) =
    ENNReal.ofReal (Real.sqrt (3 / 5)) := by
  have hmean (A : AffineTest 8 1) :
      A.lowerMean (endpointSet.indicator (fun _ ↦ 1)) = A.law endpointSet := by
    rw [A.lowerMean_eq_lintegral_law]
    exact lintegral_indicator_one endpoints_measurable
  have hpow : (ENNReal.ofReal (3 / 5)) ^ ((8 : ℕ) / (16 : ℝ)) =
      ENNReal.ofReal (Real.sqrt (3 / 5)) := by
    rw [show ((8 : ℕ) : ℝ) / 16 = 1 / 2 by norm_num,
      ENNReal.ofReal_rpow_of_pos (show (0 : ℝ) < 3 / 5 by norm_num), Real.sqrt_eq_rpow]
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (3 / 5)) := by
    have hr : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 5) := Real.le_sqrt_of_sq_le (by norm_num)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hr
  have hle (A : AffineTest 8 1) :
      (ENNReal.ofReal A.radius) ^ ((8 : ℕ) / (16 : ℝ)) ≤ 1 := by
    have hr : A.radius ≤ 1 := by nlinarith [A.norm_center_sq_add_radius_sq, sq_nonneg ‖A.center‖]
    exact ENNReal.rpow_le_one (by simpa using ENNReal.ofReal_le_ofReal hr) (by norm_num)
  have hne : leftPoint ≠ rightPoint := by
    intro h
    have hd := endpoint_dist
    norm_num [h] at hd
  apply le_antisymm
  · apply radiusWeightedFunctional_le_iff.mpr
    intro A
    rw [hmean]
    by_cases hl : leftPoint ∈ range A.point
    · by_cases hr : rightPoint ∈ range A.point
      · obtain ⟨u, hu⟩ := hl
        obtain ⟨v, hv⟩ := hr
        have huv : u ≠ v := fun h ↦ hne (hu.symm.trans (congrArg A.point h |>.trans hv))
        have hd := line_point_dist A huv
        rw [hu, hv, endpoint_dist] at hd
        have hrad : A.radius = 3 / 5 := by linarith
        rw [hrad, hpow]
        exact mul_le_of_le_one_right' (by
          have := A.isProbabilityMeasure_law (by decide)
          exact prob_le_one)
      · have hm : A.law endpointSet ≤ 1 / 2 := by
          calc A.law endpointSet ≤ A.law {leftPoint} + A.law {rightPoint} := measure_union_le _ _
            _ ≤ 1 / 2 := by rw [line_atom_off_range A hr, add_zero]; exact line_atom_le_half A _
        exact (mul_le_mul' (hle A) hm).trans (by simpa using hhalf)
    · have hm : A.law endpointSet ≤ 1 / 2 := by
        calc A.law endpointSet ≤ A.law {leftPoint} + A.law {rightPoint} := measure_union_le _ _
          _ ≤ 1 / 2 := by rw [line_atom_off_range A hl, zero_add]; exact line_atom_le_half A _
      exact (mul_le_mul' (hle A) hm).trans (by simpa using hhalf)
  · have hh := (radiusWeightedFunctional_le_iff (d := 8) (n := 1)
      (g := endpointSet.indicator (fun _ ↦ 1))).mp le_rfl shifted8
    have hm : shifted8.law endpointSet = 1 := by
      rw [endpointSet, measure_union (disjoint_singleton.mpr hne) (measurableSet_singleton _)]
      change shifted8.law {shifted8.point (negativePoint shifted8 shifted8_axis)} +
        shifted8.law {shifted8.point (positivePoint shifted8 shifted8_axis)} = 1
      rw [line_atom, line_atom, ENNReal.add_halves]
    rw [hmean, hm, mul_one] at hh
    change (ENNReal.ofReal (3 / 5)) ^ ((8 : ℕ) / (16 : ℝ)) ≤ _ at hh
    rwa [hpow] at hh

-- Normalized spherical volume integrates the constant 1 to 1. Among horizontal and all other
-- line tests, no radius exceeds 1, and the centered horizontal test attains radius 1.
example : radiusWeightedFunctional (d := 2) 1 (fun _ ↦ 1) = 1 := by
  have hmean (A : AffineTest 2 1) : A.lowerMean (fun _ ↦ 1) = 1 := by
    have := A.isProbabilityMeasure_law (by decide)
    rw [A.lowerMean_eq_lintegral_law, lintegral_const]
    simp
  apply le_antisymm
  · apply radiusWeightedFunctional_le_iff.mpr
    intro A
    rw [hmean, mul_one]
    have hr : A.radius ≤ 1 := by nlinarith [A.norm_center_sq_add_radius_sq, sq_nonneg ‖A.center‖]
    exact ENNReal.rpow_le_one (by simpa using ENNReal.ofReal_le_ofReal hr) (by norm_num)
  · have h := (radiusWeightedFunctional_le_iff (d := 2) (n := 1) (g := fun _ ↦ 1)).mp
      le_rfl centered
    rw [hmean, mul_one] at h
    change (ENNReal.ofReal 1) ^ ((2 : ℝ) / 16) ≤ _ at h
    simpa using h

-- Rewriting on the ambient sphere also works when no measurability hypothesis is available.
example (g : S₈ → ℝ≥0∞) : shifted8.lowerMean g = ∫⁻ x, g x ∂shifted8.law :=
  shifted8.lowerMean_eq_lintegral_law g

-- No direction at all lives on the unit sphere of the zero subspace, even for the integrand 1.
example : radiusWeightedFunctional (d := 2) 0 (fun _ ↦ 1) = 0 := by
  apply le_antisymm _ bot_le
  apply radiusWeightedFunctional_le_iff.mpr
  intro A
  simp [A.lowerMean_eq_lintegral_law, A.law_eq_zero]

-- There is no 3-plane in ℝ²; an empty family of tests contributes zero.
example : radiusWeightedFunctional (d := 2) 3 (fun _ ↦ 1) = 0 := by
  apply le_antisymm _ bot_le
  apply radiusWeightedFunctional_le_iff.mpr
  intro A
  have h := A.space.finrank_le
  simp [A.dimension, finrank_euclideanSpace] at h

-- The empty array has mass 1. A two-row rectangle with the same interval in both coordinates
-- has the square of the one-row mass, not the probability of one shared row.
example : FixedStream.rowsLaw ℝ 0 univ = 1 := measure_univ

example : FixedStream.rowsLaw ℝ 2 (univ.pi fun _ ↦ Icc (-1) 1) =
    (stdGaussian ℝ (Icc (-1) 1)) ^ 2 := by
  rw [FixedStream.rowsLaw_pi]
  simp

-- Execution and suffixes do not require a finite or measurable state type.
example {J : Type*} (L : FixedStream ℝ J 1) (q : J) :
    (L.suffix 1 0 q).run 0 Fin.elim0 0 = PMF.pure q := by
  rw [FixedStream.run_zero, FixedStream.suffix_initial]

private def trigger (t : ℕ) : ℝ × ℝ := if t = 1 then (2, 6) else (5, 15)

private def timed : FixedStream ℝ Bool 2 where
  initial := PMF.pure true
  transition t q obs := by
    classical
    exact if obs ∈ ({trigger t} : Set (ℝ × ℝ)) then PMF.pure (!q) else PMF.pure q
  output q := Measure.dirac (cond q 1 0)
  output_probability _ := inferInstance

private def twoRows : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5

example : timed.BorelRules := by
  classical
  apply timed.borelRules_iff.mpr
  intro t q a
  simp only [timed, apply_ite (fun p : PMF Bool ↦ p a)]
  exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const

-- At signal 3, the labels are 6 and 15. Starting at true, both rows flip the state.
example : timed.run 3 twoRows 1 = PMF.pure false := by
  rw [timed.run_succ 3 twoRows 0 (by decide), timed.run_zero, timed, PMF.pure_bind]
  norm_num [twoRows, trigger, real_inner_comm, RCLike.inner_apply]

private theorem terminal_timed : timed.run 3 twoRows 2 = PMF.pure true := by
  rw [timed.run_succ 3 twoRows 1 (by decide), timed.run_succ 3 twoRows 0 (by decide),
    timed.run_zero, timed, PMF.pure_bind]
  norm_num [twoRows, trigger, real_inner_comm, RCLike.inner_apply, PMF.pure_bind]

example : timed.run 3 twoRows 3 = PMF.pure true := by
  rw [timed.run_succ_of_le 3 twoRows (by decide), terminal_timed]

private def singleRow : Fin 1 → ℝ := fun _ ↦ 2

-- Both suffixes restart at false. At offset 0 the row flips the state; at offset 1 it does not.
example : (timed.suffix 1 1 false).run 3 singleRow 0 = PMF.pure false := by
  rw [FixedStream.run_zero, FixedStream.suffix_initial]

private theorem one_row_flips : (timed.suffix 0 1 false).run 3 singleRow 1 = PMF.pure true := by
  rw [FixedStream.run_succ _ _ _ 0 (by decide), FixedStream.run_zero, FixedStream.suffix_initial,
    PMF.pure_bind, FixedStream.suffix_transition]
  norm_num [timed, singleRow, trigger, real_inner_comm, RCLike.inner_apply]

-- Reading this row gives output 1, although the initial state would have emitted 0.
example : (timed.suffix 0 1 false).outputLaw 3 singleRow {1} = 1 := by
  rw [FixedStream.outputLaw_apply _ _ _ (measurableSet_singleton _), one_row_flips,
    Fintype.sum_bool, FixedStream.suffix_output, FixedStream.suffix_output]
  simp [timed, PMF.pure_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]

example : (timed.suffix 1 1 false).run 3 singleRow 1 = PMF.pure false := by
  rw [FixedStream.run_succ _ _ _ 0 (by decide), FixedStream.run_zero, FixedStream.suffix_initial,
    PMF.pure_bind, FixedStream.suffix_transition]
  norm_num [timed, singleRow, trigger]

-- Dirac mass at zero is a valid ambient output, but fails angular unit concentration.
example : ¬ timed.UnitConcentrated := by
  intro h
  have hf := (timed.unitConcentrated_iff.mp h) false
  have hs : MeasurableSet {y : ℝ | ‖y‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  change Measure.dirac (0 : ℝ) {y : ℝ | ‖y‖ = 1} = 1 at hf
  rw [Measure.dirac_apply' _ hs] at hf
  simp at hf

private def coin : PMF Bool :=
  PMF.ofFintype (fun q ↦ cond q (3 / 4) (1 / 4)) (by
    rw [Fintype.sum_bool]
    change (3 : ℝ≥0∞) / 4 + 1 / 4 = 1
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by simp))

private def mixed : FixedStream ℝ Bool 1 where
  initial := coin
  transition _ q _ := PMF.pure q
  output q := Measure.dirac (cond q 1 0)
  output_probability _ := inferInstance

-- Both states survive the identity transition. The 0 event receives only the false state's
-- quarter of the mass, the 1 event only the true state's three quarters.
private theorem run_mixed : mixed.run 3 singleRow 1 = coin := by
  rw [mixed.run_succ 3 singleRow 0 (by decide), mixed.run_zero]
  exact PMF.bind_pure _

example : mixed.outputLaw 3 singleRow {0} = 1 / 4 := by
  rw [mixed.outputLaw_apply 3 singleRow (measurableSet_singleton _), run_mixed, Fintype.sum_bool]
  simp [mixed, coin, PMF.ofFintype_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]

example : mixed.outputLaw 3 singleRow {1} = 3 / 4 := by
  rw [mixed.outputLaw_apply 3 singleRow (measurableSet_singleton _), run_mixed, Fintype.sum_bool]
  simp [mixed, coin, PMF.ofFintype_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]

-- The zero-row suffix emits the output at its specified state, without reading a row.
example : (timed.suffix 2 0 false).outputLaw 3 Fin.elim0 {0} = 1 := by
  rw [FixedStream.outputLaw_apply _ _ _ (measurableSet_singleton _), FixedStream.run_zero,
    FixedStream.suffix_initial, Fintype.sum_bool, FixedStream.suffix_output, FixedStream.suffix_output]
  simp [timed, PMF.pure_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
