/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MinimumConditionCountable
import MathlibExt.GroupTheory.MinimumConditionCountable.CosetRelations

/-!
# Checks for the minimum condition on subgroups
-/

open MathlibExt.GroupTheory.MinimumConditionCountable
open MathlibExt.GroupTheory.MinimumConditionCountable.Rotations
open MathlibExt.GroupTheory.MinimumConditionCountableKourovka9Problem79Wanted

-- The refutation uses the strict inclusion order on all subgroups, not just normal ones.
example : ¬ ∀ (G : Type) [Group G], WellFoundedLT (Subgroup G) → Countable G :=
  minConditionCountable_refuted

-- The first stage can start even at the trivial group.
example : Initial Unit ∧ Powers Unit ∧ Pairs Unit := by
  have h : NoInv Unit := fun _ _ => Subsingleton.elim _ _
  exact ⟨Base.initial h, powers_of_minimum inferInstance h, pairs_of_minimum inferInstance h⟩

-- The negation gives a group with the minimum condition on all subgroups.
example : ∃ (G : Type) (_ : Group G), Uncountable G ∧ WellFoundedLT (Subgroup G) := by
  by_contra! h
  apply minConditionCountable_refuted
  intro G inst hw
  by_contra hn
  exact h G inst (not_countable_iff.mp hn) hw
