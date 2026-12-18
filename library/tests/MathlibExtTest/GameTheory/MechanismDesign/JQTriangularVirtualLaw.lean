/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQTriangularVirtualLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open Real Set Filter Topology MeasureTheory

/-- Top value `3`, scale `3/2`: the atom at `3` has mass `1/3` and the knot is at `1/3`. -/
private noncomputable def triangle : TriParam := ⟨3, 3 / 2, by norm_num, by norm_num⟩

private lemma triangle_v : triangle.v = 3 := rfl
private lemma triangle_r : triangle.r = 3 / 2 := rfl

-- The two atoms: mass `2/3` at `-3/2` and `1/3` at `3`, and none at `+3/2`.
example : (triangularVirtualLaw triangle).real {-(3 / 2 : ℝ)} = 2 / 3 := by
  have h := triangularVirtualLaw_real_singleton_neg triangle
  rw [triangle_v, triangle_r] at h
  rw [h]; norm_num

example : (triangularVirtualLaw triangle).real {(3 : ℝ)} = 1 / 3 := by
  have h := triangularVirtualLaw_real_singleton_top triangle
  rw [triangle_v, triangle_r] at h
  rw [h]; norm_num

example : (triangularVirtualLaw triangle).real {(3 / 2 : ℝ)} = 0 := by
  rw [triangularVirtualLaw_real_eq triangle (measurableSet_singleton _), triangle_v, triangle_r]
  norm_num

-- The CDF is `0` below the low atom.
example : (triangularVirtualLaw triangle).real (Iic (-2)) = 0 := by
  rw [triangularVirtualLaw_real_Iic, triangle_v, triangle_r]; norm_num

example : (triangularVirtualLaw triangle).real (Iic 2) = 2 / 3 := by
  rw [triangularVirtualLaw_real_Iic, triangle_v, triangle_r]; norm_num

-- Negative thresholds differ at the low atom, but both conventions give `2/3` at `-1`.
example : (triangularVirtualLaw triangle).real (Iic (-(3 / 2 : ℝ))) = 2 / 3 ∧
    (triangularVirtualLaw triangle).real (Iio (-(3 / 2 : ℝ))) = 0 ∧
    (triangularVirtualLaw triangle).real (Iic (-1)) = 2 / 3 ∧
    (triangularVirtualLaw triangle).real (Iio (-1)) = 2 / 3 := by
  simp only [triangularVirtualLaw_real_Iic, triangularVirtualLaw_real_Iio, triangle_v, triangle_r]
  norm_num

-- Closed versus strict at the atom `3`.
example : (triangularVirtualLaw triangle).real (Iic 3) = 1 := by
  rw [triangularVirtualLaw_real_Iic, triangle_v, triangle_r]; norm_num

example : (triangularVirtualLaw triangle).real (Iio 3) = 2 / 3 := by
  rw [triangularVirtualLaw_real_Iio, triangle_v, triangle_r]; norm_num

-- Two-sided derivatives on both open branches (the knot is `1/3`).
example : HasDerivAt (revenueCurve (triLaw triangle)) 3 (1 / 4) :=
  hasDerivAt_revenueCurve_triLaw_of_lt triangle (by norm_num)
    (by rw [triangle_v, triangle_r]; norm_num)

example : HasDerivAt (revenueCurve (triLaw triangle)) (-(3 / 2)) (1 / 2) :=
  hasDerivAt_revenueCurve_triLaw_of_gt triangle (by rw [triangle_v, triangle_r]; norm_num)
    (by norm_num)

-- The bridge applied to `RevenueCurveLaw.virtualLaw_real_Ici`: the virtual quantile of the raw
-- revenue curve at `3` is the atom mass `1/3`, and at `-3/2` it is `1`.
example : virtualQuantile (revenueCurve (triLaw triangle)) 3 = 1 / 3 := by
  rw [← virtualLaw_real_Ici (concaveOn_revenueCurve_triLaw triangle),
    ← triangularVirtualLaw_eq_virtualLaw, triangularVirtualLaw_real_eq triangle measurableSet_Ici,
    triangle_v, triangle_r]
  norm_num

example : virtualQuantile (revenueCurve (triLaw triangle)) (-(3 / 2)) = 1 := by
  rw [← virtualLaw_real_Ici (concaveOn_revenueCurve_triLaw triangle),
    ← triangularVirtualLaw_eq_virtualLaw, triangularVirtualLaw_real_eq triangle measurableSet_Ici,
    triangle_v, triangle_r]
  norm_num

-- The bridge applied to `RevenueCurveLaw.add_integral_virtualLaw_real_Ici_eq`: the positive
-- virtual tail integrates to the revenue `3 · 1/3 = 1` of the price `3`.
example : ∫ x in Ioi 0, (triangularVirtualLaw triangle).real (Ici x) = 1 := by
  rw [integral_triangularVirtualLaw_real_Ici, triangle_v, triangle_r]; norm_num

-- The grid buyer's atom mass is Definition 1's quantile.
example : (contGridTriParam (by norm_num : (1 : ℝ) ≤ 2) 1 0).r /
    ((contGridTriParam (by norm_num : (1 : ℝ) ≤ 2) 1 0).v +
      (contGridTriParam (by norm_num : (1 : ℝ) ≤ 2) 1 0).r) =
    triangularMonopolyQuantile (contGridPrice 2 1 0) (contGridIncrement 2 1 0) :=
  contGridTriParam_atom _ 1 0

-- The product CDF is the probability of an actual joint box, here at a grid price and at `0`.
example : (Measure.pi (contGridVirtualLaw (by norm_num : (1 : ℝ) ≤ 2) 1)).real
    (Set.univ.pi (fun _ => Set.Iic (3 : ℝ))) = contGridVirtualCDF 2 1 3 :=
  (contGridVirtualCDF_eq_joint (by norm_num) (by norm_num) 1).symm

example : (Measure.pi (contGridVirtualLaw (by norm_num : (1 : ℝ) ≤ 2) 1)).real
    (Set.univ.pi (fun _ => Set.Iic (0 : ℝ))) = contGridVirtualCDF 2 1 0 :=
  (contGridVirtualCDF_eq_joint (by norm_num) le_rfl 1).symm

/-! Negative thresholds: take `x` one below the low atom `-r₀` of grid buyer `0` (`γ = 2`,
`n = 1`). Every grid index is active and every factor is positive, so the product is positive,
but the joint box has probability `0`. -/

private noncomputable def xLow : ℝ := -(contGridTriParam (by norm_num : (1 : ℝ) ≤ 2) 1 0).r - 1

example : contGridActive 2 1 xLow = Finset.range (contGridLast 1 + 1) := by
  unfold contGridActive
  refine Finset.filter_true_of_mem fun k _ => ?_
  have h1 := contGridPrice_gt (by norm_num : (1 : ℝ) ≤ 2) 1 k
  have hr := (contGridTriParam (by norm_num : (1 : ℝ) ≤ 2) 1 0).r_pos
  unfold xLow
  linarith

private lemma contGridVirtualCDF_xLow_pos : 0 < contGridVirtualCDF 2 1 xLow := by
  unfold contGridVirtualCDF
  refine Finset.prod_pos fun k _ => ?_
  have h := (triangularMonopolyQuantile_mem (zero_lt_one.trans
    (contGridPrice_gt (by norm_num : (1 : ℝ) ≤ 2) 1 k))
    (contGridIncrement_nonneg (by norm_num : (1 : ℝ) ≤ 2) 1 k)).2
  linarith

private lemma joint_xLow_eq_zero :
    (Measure.pi (contGridVirtualLaw (by norm_num : (1 : ℝ) ≤ 2) 1)).real
      (Set.univ.pi (fun _ => Set.Iic xLow)) = 0 := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_eq_zero (i := 0) (Finset.mem_univ _) ?_
  change (triangularVirtualLaw (contGridTriParam (by norm_num : (1 : ℝ) ≤ 2) 1 0)).real
    (Set.Iic xLow) = 0
  have hlt : xLow < -(contGridTriParam (by norm_num : (1 : ℝ) ≤ 2) 1 0).r := by
    unfold xLow; linarith
  rw [triangularVirtualLaw_real_Iic, ite_eq_left hlt]

-- So the identity of `contGridVirtualCDF_eq_joint` is false without `0 ≤ x`.
example : contGridVirtualCDF 2 1 xLow ≠ (Measure.pi (contGridVirtualLaw
    (by norm_num : (1 : ℝ) ≤ 2) 1)).real (Set.univ.pi (fun _ => Set.Iic xLow)) := by
  rw [joint_xLow_eq_zero]; exact contGridVirtualCDF_xLow_pos.ne'

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.triangularVirtualLaw_eq_virtualLaw'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangularVirtualLaw_eq_virtualLaw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.triangularVirtualLaw_real_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangularVirtualLaw_real_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.triangularVirtualLaw_real_Iic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangularVirtualLaw_real_Iic

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.triangularVirtualLaw_real_Iio'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangularVirtualLaw_real_Iio

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.hasDerivAt_revenueCurve_triLaw_of_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_revenueCurve_triLaw_of_lt

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.hasDerivAt_revenueCurve_triLaw_of_gt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_revenueCurve_triLaw_of_gt

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_triangularVirtualLaw_real_Ici'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_triangularVirtualLaw_real_Ici

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.contGridVirtualCDF_eq_joint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contGridVirtualCDF_eq_joint
