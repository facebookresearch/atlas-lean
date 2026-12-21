/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.MinusFiveIdealClass
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

open NumberField

-- The generator statement recovers the cardinality without counting reduced forms.
example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : 𝓞 K) (hθ : θ ^ 2 = -5) : classNumber K = 2 := by
  obtain ⟨_, _, _, horder, hgen⟩ := classGroup_generated_by_two_one_add_sqrt_neg_five hK θ hθ
  rw [orderOf_eq_card_of_zpowers_eq_top hgen, Nat.card_eq_fintype_card] at horder
  exact horder

#print axioms NumberField.classGroup_generated_by_two_one_add_sqrt_neg_five
