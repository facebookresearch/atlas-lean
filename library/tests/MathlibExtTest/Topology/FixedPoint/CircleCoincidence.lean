/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FixedPoint.CircleCoincidence
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic

noncomputable section

open CircleCoincidence Set Function Topology
open AddCircle (circleMapDegree circleMapDegree_eq_lift)

namespace CircleCoincidenceTest

-- A negative difference -3 really gives three points as well as three classes.
example : Nat.card (Coin (affine (-2) 0) (affine 1 0)) = 3 := by
  let e := affineLabels (-2) 1 (by decide)
  exact (Nat.card_congr e.symm).trans (Nat.card_zmod _)
example : IsLeast {k : ℕ | ∃ (F G : C(UnitAddCircle, UnitAddCircle)),
    (affine (-2) 0).Homotopic F ∧ (affine 1 0).Homotopic G ∧ Finite (Coin F G) ∧
      Nat.card (Coin F G) = k} 3 := by
  simpa only [degree_affine, show ((-2 : ℤ) - 1).natAbs = 3 by decide] using
    minimum (affine (-2) 0) (affine 1 0)

-- Equal degrees do not mean that every coincidence belongs to one class. The tent map is
-- four times the distance to zero, reduced modulo one. Its zero and two quarter-turns are
-- distinct coincidences with the constant zero map. The quarter-turns agree in label.
private def tent : C(UnitAddCircle, UnitAddCircle) :=
  ⟨fun x ↦ (↑(4 * ‖x‖) : UnitAddCircle), by fun_prop⟩
private def zeroMap : C(UnitAddCircle, UnitAddCircle) := 0
private def mainLift : RealLift tent :=
  ⟨⟨fun r ↦ 4 * ‖(r : UnitAddCircle)‖, by fun_prop⟩, fun _ ↦ rfl⟩
private def zeroLift : RealLift zeroMap := ⟨0, fun _ ↦ rfl⟩
private lemma zero_degrees : circleMapDegree tent = 0 ∧ circleMapDegree zeroMap = 0 := by
  constructor
  · apply Int.cast_injective (α := ℝ)
    rw [circleMapDegree_eq_lift tent mainLift.val mainLift.property]
    change 4 * ‖((1 : ℝ) : UnitAddCircle)‖ - 4 * ‖((0 : ℝ) : UnitAddCircle)‖ = _
    rw [AddCircle.coe_period, AddCircle.coe_zero]; simp
  · apply Int.cast_injective (α := ℝ)
    rw [circleMapDegree_eq_lift zeroMap zeroLift.val zeroLift.property]; simp [zeroLift]
private def origin : Coin tent zeroMap := ⟨0, by simp [tent, zeroMap]⟩
private lemma quarters (sign : Bool) :
    4 * ‖(↑(if sign then (1 / 4 : ℝ) else -1 / 4) : UnitAddCircle)‖ = 1 := by
  cases sign <;> rw [UnitAddCircle.norm_eq] <;>
    norm_num [show round (1 / 4 : ℝ) = 0 by apply round_eq_zero_iff.mpr; constructor <;> norm_num,
      show round (-1 / 4 : ℝ) = 0 by apply round_eq_zero_iff.mpr; constructor <;> norm_num]
private def quarter (b : Bool) : Coin tent zeroMap := ⟨↑(if b then (1 / 4 : ℝ) else -1 / 4), by
  change (↑(4 * ‖(↑(if b then (1 / 4 : ℝ) else -1 / 4) : UnitAddCircle)‖) : UnitAddCircle) = 0
  rw [quarters]; exact AddCircle.coe_period 1⟩
private lemma label_zero : label mainLift zeroLift origin = QuotientAddGroup.mk (0 : ℤ) := by
  apply label_formula mainLift zeroLift origin 0 0 (by rfl); simp [mainLift, zeroLift]
private lemma label_quarter (b : Bool) :
    label mainLift zeroLift (quarter b) = QuotientAddGroup.mk (1 : ℤ) := by
  apply label_formula mainLift zeroLift _ (if b then (1 / 4 : ℝ) else -1 / 4) 1 rfl
  simpa [mainLift, zeroLift] using quarters b
example : Nielsen tent zeroMap (quarter true) (quarter false) ∧
    ¬ Nielsen tent zeroMap origin (quarter true) := by
  constructor
  · rw [nielsen_iff mainLift zeroLift, label_quarter, label_quarter]
  · rw [nielsen_iff mainLift zeroLift, label_zero, label_quarter, QuotientAddGroup.eq_iff_sub_mem]
    change (0 - 1 : ℤ) ∉ AddSubgroup.zmultiples (circleMapDegree tent - circleMapDegree zeroMap)
    simp [zero_degrees.1, zero_degrees.2]

-- The lower bound does not use Nat.card of an infinite set. In the equal-degree case even
-- identical maps (every point a coincidence) have homotopic representatives with none.
example : ∃ F G : C(UnitAddCircle, UnitAddCircle), tent.Homotopic F ∧ tent.Homotopic G ∧
    IsEmpty (Coin F G) := by
  obtain ⟨F, G, hf, hg, hfin, hc⟩ := (minimum tent tent).1
  rw [sub_self] at hc
  exact ⟨F, G, hf, hg, (Nat.card_eq_zero.mp hc).resolve_right (not_infinite_iff_finite.mpr hfin)⟩

-- Positive and negative degrees are distinguished before taking the absolute value: at 1/3
-- the -2 and +1 maps agree, with signed displacement -1 (or -4 at representative 4/3).
private def linLift (d : ℤ) : RealLift (affine d 0) :=
  ⟨⟨fun r ↦ d • r, by fun_prop⟩, fun r ↦ by rw [affine_apply]; simp⟩
private def third : Coin (affine (-2) 0) (affine 1 0) :=
  ⟨(↑(1 / 3 : ℝ) : UnitAddCircle), by
    rw [affine_apply, affine_apply, add_right_cancel_iff, ← sub_eq_zero, sub_eq_add_neg,
      ← sub_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr; exact ⟨-1, by norm_num⟩⟩
example : label (linLift (-2)) (linLift 1) third = QuotientAddGroup.mk (-1 : ℤ) ∧
    label (linLift (-2)) (linLift 1) third = QuotientAddGroup.mk (-4 : ℤ) := by
  constructor
  · apply label_formula _ _ _ (1 / 3) (-1) rfl; norm_num [linLift, zsmul_eq_mul]
  · apply label_formula _ _ _ (4 / 3) (-4) _ (by norm_num [linLift, zsmul_eq_mul])
    change (↑(4 / 3 : ℝ) : UnitAddCircle) = ↑(1 / 3 : ℝ)
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, AddCircle.coe_add, AddCircle.coe_period, add_zero]
example : Nat.card (Quotient (classes (affine (-2) 0) (affine 1 0))) = 3 := by
  let e := classEquiv (linLift (-2)) (linLift 1) (by rw [degree_affine, degree_affine]; decide)
  rw [Nat.card_congr e, Nat.card_zmod, degree_affine, degree_affine]; decide

end CircleCoincidenceTest
