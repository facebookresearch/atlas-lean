/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to single-machine weighted completion time with chains: tests

The scheduling instances of the graph with two vertices and one edge. The target `1` gives a
yes-instance and the target `2` a no-instance, since the two endpoints of the edge are not
independent. The target `3` exceeds the number of vertices and gives a malformed instance.
NP-hardness follows from the reduction.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletionHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete ChainsUnitReleaseWeightedCompletion
open Cslib.Complexity

-- One slot per round: the chains take the slots `0, 1` and `2, 3`, at the cost `2 * 2 + 2 * 4`.
example : build ([true, true], 2, [(0, 1)], 1, 0) =
    ([(0, 0), (0, 0), (1, 2), (1, 2)], [(0, 2), (1, 3)], 12) := by decide

example : chainsUnitReleaseWeightedCompletionDec
    (bitEncode (build ([true, true], 2, [(0, 1)], 1, 0))) = true :=
  (dec_build (by decide)).mpr ⟨{0}, by decide, fun p u hu w hw _ _ => by
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]⟩

-- Two slots per round: both endpoints of the edge wait for the second one.
example : build ([true, true], 2, [(0, 1)], 2, 0) =
    ([(1, 0), (1, 0), (2, 2), (2, 2)], [(0, 2), (1, 3)], 14) := by decide

example : chainsUnitReleaseWeightedCompletionDec
    (bitEncode (build ([true, true], 2, [(0, 1)], 2, 0))) = false := by
  rw [Bool.eq_false_iff, Ne, dec_build (by decide)]
  rintro ⟨S, hS, h⟩
  obtain rfl := Finset.card_eq_iff_eq_univ S |>.mp hS
  exact absurd (h 0 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide) (by decide)) (by decide)

-- The arc from job `0` to job `0` is malformed, as there are no jobs.
example : build ([true, true], 2, [(0, 1)], 3, 0) = ([], [(0, 0)], 0) := by decide

-- SAT reduces to the problem, so the problem is NP-hard.
example : NPHard chainsUnitReleaseWeightedCompletionDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_chainsUnitReleaseWeightedCompletion

end CSLibExtTest.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletionHardness
