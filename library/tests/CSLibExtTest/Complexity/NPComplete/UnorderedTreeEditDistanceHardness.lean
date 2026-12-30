/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UnorderedTreeEditDistanceHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Complexity.NPComplete.UnorderedTreeEditDistanceMemNP

/-! # Tests for the reduction to unordered tree edit distance -/

namespace MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance

open Cslib.Complexity Cslib.Complexity.Karp

example : NPComplete unorderedTreeEditDistanceDec :=
  ⟨unorderedTreeEditDistance_mem_NP, NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_unorderedTreeEditDistance⟩

-- Empty graph, missing unary delimiter, missing pair bit, and oversized cover.
example : reduce (encodeKG 0 0 []) = ([(0, 0)], [(0, 0)], 0) := by decide
example : reduce [false] = ([], [], 0) := by decide
example : reduce (encodeKG 1 2 []) = ([], [], 0) := by decide
example : reduce (encodeKG 2 1 []) = ([], [], 0) := by decide

-- A single edge has two copies, below different vertex nodes.
example : reduce (encodeKG 1 2 [true]) =
    ([(0, 0), (1, 1), (1, 1), (2, 2), (3, 2)], [(0, 0), (1, 1), (1, 2)], 2) := by decide

-- A single deleted branch can expose both edge labels of this three-vertex path.
example : UnorderedTreeEditDistanceFeasible (trees 3 1 [(0, 1), (1, 2)]) := by
  apply ofCover (by decide) {1} (by decide)
  decide

-- With no deleted branch, neither copy of the edge can reach the root.
example : ¬ UnorderedTreeEditDistanceFeasible (trees 2 0 [(0, 1)]) := by
  intro h
  obtain ⟨c, hc, hit⟩ := toCover (by decide) (by decide) h
  rw [Finset.card_eq_zero.mp hc] at hit
  simpa using hit 0

end MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance
