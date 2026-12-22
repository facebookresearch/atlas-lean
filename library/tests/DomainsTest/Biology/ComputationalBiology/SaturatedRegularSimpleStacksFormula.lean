/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksFormula

/-!
# Tests for the stack coefficient formula

Compare the series coefficients with direct enumeration at the shortest allowed length,
with adjacent pairs allowed, and with a positive minimum hairpin.
-/

namespace DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksFormula

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfOdd
open WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

example : saturatedFormula 1 0 0 = 1 := by
  rw [← saturatedCount_eq_saturatedFormula _ _ _ le_rfl le_rfl,
    saturatedCount_zero_of_le (by decide)]
  rfl

example : saturatedFormula 4 3 0 = 1 := by
  rw [← saturatedCount_eq_saturatedFormula _ _ _ (by decide) le_rfl,
    saturatedCount_zero_of_le (by decide)]
  rfl

example : saturatedFormula 2 3 2 = 0 := by
  rw [← saturatedCount_eq_saturatedFormula _ _ _ (by decide) (by decide), saturatedCount,
    structures_unit_eq]
  decide

example : saturatedFormula 1 4 2 = 2 := by
  rw [← saturatedCount_eq_saturatedFormula _ _ _ le_rfl (by decide), saturatedCount,
    structures_unit_eq]
  decide

example : saturatedFormula 2 5 1 = 4 := by
  rw [← saturatedCount_eq_saturatedFormula _ _ _ (by decide) (by decide), saturatedCount,
    structures_unit_eq]
  decide

example : saturatedFormula 3 5 1 = 3 := by
  rw [← saturatedCount_eq_saturatedFormula _ _ _ (by decide) (by decide), saturatedCount,
    structures_unit_eq]
  decide

example : (stackSet 2 (NoAdd 2) 6 2).card = 1 := by
  rw [card_stackSet_noAdd, saturatedCount, structures_unit_eq]
  decide

example : ExtZ 2 2 (∅ : Finset (ℕ × ℕ)) ∧ ¬ExtZ 1 2 ∅ := by
  refine ⟨fun v hv h => by omega, fun h => h 1 (by decide) le_rfl ?_⟩
  simp [Ext, Free]

end DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksFormula
