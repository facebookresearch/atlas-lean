/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StablePathsSolvabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.StablePathsSolvability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MathlibExt.GameTheory.StablePaths

/-- The decision problem accepts exactly the encodings of solvable well-formed instances. -/
example (i : StablePathsInstance) :
    stablePathsSolvableDec (bitEncode i) = true ↔ StablePathsSolvable i := by
  simp [stablePathsSolvableDec, bitDecode_bitEncode]

/-- A lone destination is solvable: the trivial path there is a stable assignment. -/
private theorem single_solvable : StablePathsSolvable ((1, 0, [], []) : StablePathsInstance) := by
  have hw : WellFormed ((1, 0, [], []) : StablePathsInstance) := by decide
  refine ⟨hw, Function.update (fun _ ↦ none) (dest _ hw)
    (some ⟨SimpleGraph.Walk.nil, (toInstance _ hw).nil_mem⟩), ?_⟩
  rw [Instance.isStable_iff]
  exact ⟨by simp, fun u hu ↦ absurd (Subsingleton.elim _ _) hu⟩

/-- The decision problem accepts the lone destination. -/
example : stablePathsSolvableDec (bitEncode ((1, 0, [], []) : StablePathsInstance)) = true := by
  simp [stablePathsSolvableDec, bitDecode_bitEncode, single_solvable]

/-- A vertex `1` with the single permitted path `1 0` of rank `1` is well formed. -/
example : WellFormed ((2, 0, [(1, 0)], [([1, 0], 1)]) : StablePathsInstance) := by
  decide

/-- Malformed: two paths at `1` through different next hops (`0` and `2`) with equal ranks; a
listed path at the destination; a path using a missing edge; a rank zero. -/
example :
    ¬ WellFormed ((3, 0, [(1, 0), (2, 0), (1, 2)], [([1, 0], 1), ([1, 2, 0], 1)]) :
      StablePathsInstance) ∧
    ¬ WellFormed ((2, 0, [(1, 0)], [([0], 1)]) : StablePathsInstance) ∧
    ¬ WellFormed ((3, 0, [(1, 0)], [([1, 2, 0], 1)]) : StablePathsInstance) ∧
    ¬ WellFormed ((2, 0, [(1, 0)], [([1, 0], 0)]) : StablePathsInstance) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Paths at `1` through different next hops with different ranks are well formed. -/
example :
    WellFormed ((3, 0, [(1, 0), (2, 0), (1, 2)], [([1, 0], 1), ([1, 2, 0], 2)]) :
      StablePathsInstance) := by
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : stablePathsSolvableDec [true] = false := by
  have h : bitDecode (α := StablePathsInstance) [true] = none := rfl
  simp [stablePathsSolvableDec, h]

end MetaMathlibExt.Complexity.NPComplete.StablePathsSolvability
