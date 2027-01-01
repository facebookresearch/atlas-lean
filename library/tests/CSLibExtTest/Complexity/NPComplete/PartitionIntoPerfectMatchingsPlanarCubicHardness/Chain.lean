/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Chain

/-! # Boundary cases of the signed triple table -/

open Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

example : ∃ a, (Chain.table 0 0 []).accepts a := Chain.empty

example : ¬∃ a, (Chain.table 1 1 (paddedBits 1 [[]])).accepts a := by
  intro h
  have := (Chain.padded_iff (φ := [[]]) (n := 1) (by decide) (by simp)).mp h
  simp [cnfSat, clauseSat] at this

example : ∃ a, (Chain.table 1 1 (paddedBits 1 [[some false]])).accepts a := by
  apply (Chain.padded_iff (φ := [[some false]]) (n := 1) (by decide) (by simp)).mpr
  refine ⟨[false], fun c h => ?_⟩
  obtain rfl := List.mem_singleton.mp h
  exact ⟨0, false, rfl, rfl⟩
