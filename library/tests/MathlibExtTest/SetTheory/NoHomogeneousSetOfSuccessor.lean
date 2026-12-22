/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.NoHomogeneousSetOfSuccessor

/-!
# Failure of the pair partition relations at the continuum and at ℵ₁
-/

open Cardinal MetaMathlibExt MathlibExt.SetTheory.InfinitaryCombinatoricsWanted
open MathlibExt.Combinatorics.AlephOmegaPartitionSumErdosProblem1219Wanted

example : ¬ PartitionRelation ((2 : Cardinal.{0}) ^ ℵ₀) 2 2 (fun _ ↦ ℵ₁) := by
  simpa only [succ_aleph0] using (not_partitionRelation_two_power_of_aleph0_le ℵ₀ le_rfl).1

example : ¬ ArrowsPairs ℵ₁ ℵ₁ := by
  rw [← partitionRelation_two_two_iff_arrowsPairs
    ((show (2 : Cardinal.{0}) ≤ ℵ₀ by simp).trans aleph0_lt_aleph_one.le) le_rfl]
  simpa only [succ_aleph0] using (not_partitionRelation_two_power_of_aleph0_le ℵ₀ le_rfl).2
