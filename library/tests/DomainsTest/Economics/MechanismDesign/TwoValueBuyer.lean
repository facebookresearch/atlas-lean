/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.TwoValueBuyer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the buyer with value 1 or 3

The revenue bound covers negative charges; the two intermediate inequalities are separately
usable; the posted price `3` passes all four comparisons; and full extraction fails only the
high type's incentive constraint.
-/

namespace DomainsTest.Economics.MechanismDesign.TwoValueBuyer

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer

/-- A menu that pays the low type `1` and sells to the high type for `2`. -/
def subsidyMenu : Menu where
  qL := 0
  tL := -1
  qH := 1
  tH := 2

example : ProbabilityMenu subsidyMenu := by
  simp only [ProbabilityMenu, subsidyMenu]
  norm_num

example : IndividuallyRational 1 3 subsidyMenu ∧ IncentiveCompatible 1 3 subsidyMenu := by
  simp only [IndividuallyRational, IncentiveCompatible, utility, subsidyMenu]
  norm_num

/-- The bound applies to a menu with a negative charge. -/
example : revenue subsidyMenu ≤ 3 / 2 := by
  refine revenue_le _ ?_ ?_ ?_ <;>
    simp only [ProbabilityMenu, IndividuallyRational, IncentiveCompatible, utility,
      subsidyMenu] <;> norm_num

example : revenue subsidyMenu = 1 / 2 := by
  simp only [revenue, revenueAt, subsidyMenu]
  norm_num

/-- Both intermediate inequalities, at an arbitrary menu. -/
example (m : Menu) (hm : ProbabilityMenu m) (hir : IndividuallyRational 1 3 m)
    (hic : IncentiveCompatible 1 3 m) :
    m.tL + m.tH ≤ 3 * m.qH - m.qL ∧ 3 * m.qH - m.qL ≤ 3 :=
  ⟨charge_sum_le m hir.1 hic.1, three_mul_sub_le m hm.1 hm.2.2.2⟩

/-- The posted price `3` makes both intermediate inequalities tight. -/
example : postedThree.tL + postedThree.tH = 3 * postedThree.qH - postedThree.qL ∧
    3 * postedThree.qH - postedThree.qL = 3 := by
  simp only [postedThree]
  norm_num

example : revenue postedThree = 3 / 2 := postedThree_revenue

/-- Full extraction passes participation and the low type's incentive constraint; it fails
the high type's. -/
example : IndividuallyRational 1 3 fullExtraction ∧
    utility 1 fullExtraction.qH fullExtraction.tH ≤ utility 1 fullExtraction.qL fullExtraction.tL ∧
    ¬ utility 3 fullExtraction.qL fullExtraction.tL ≤
      utility 3 fullExtraction.qH fullExtraction.tH := by
  simp only [IndividuallyRational, utility, fullExtraction]
  norm_num

example : ¬ IncentiveCompatible 1 3 fullExtraction := fullExtraction_not_incentiveCompatible

/-- The bound `3 / 2` is not a bound without incentive compatibility. -/
example : ¬ ∀ m : Menu, ProbabilityMenu m → IndividuallyRational 1 3 m → revenue m ≤ 3 / 2 := by
  intro h
  have := h fullExtraction fullExtraction_probabilityMenu fullExtraction_individuallyRational
  rw [fullExtraction_revenue] at this
  norm_num at this

example : revenueAt (3 / 4) (1 / 4) postedThree < revenueAt (3 / 4) (1 / 4) postedOne := by
  rw [revenueAt_quarter.1, revenueAt_quarter.2]
  norm_num

end DomainsTest.Economics.MechanismDesign.TwoValueBuyer
