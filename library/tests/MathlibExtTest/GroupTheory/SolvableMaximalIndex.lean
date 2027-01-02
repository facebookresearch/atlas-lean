/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import MathlibExt.GroupTheory.SolvableMaximalIndex

open MulAction Subgroup

-- The index need not be prime: a point stabilizer in S₄ has index four.
example (x : Fin 4) :
    let M := stabilizer (Equiv.Perm (Fin 4)) x
    M.index = 4 ∧ IsPrimePow M.index := by
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (by simp)
  refine ⟨?_, isPrimePow_index_of_isCoatom_of_isSolvable ?_⟩
  · simp [index_stabilizer_of_transitive]
  · exact IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive _ _

-- A maximal subgroup of index six obstructs solvability.
example {G : Type*} [Group G] [Finite G] {M : Subgroup G} (hM : IsCoatom M)
    (h : M.index = 6) : ¬ Group.IsSolvable G := by
  intro hG
  have hpow := isPrimePow_index_of_isCoatom_of_isSolvable hM
  rw [h] at hpow
  exact (by decide : ¬ IsPrimePow (6 : ℕ)) hpow
