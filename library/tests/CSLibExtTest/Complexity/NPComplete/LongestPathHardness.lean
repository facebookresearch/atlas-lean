/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LongestPathHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to LONGEST PATH

The reduction makes LONGEST PATH NP-hard. On the two-vertex path graph, the reduction's
construction adds the vertices `2` and `3`, each joined to both old vertices, and the path
`2, 0, 1, 3` then has the three required edges; the instance without vertices, the image of
every malformed input, is rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.LongestPathHardness

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.LongestPath

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec longestPathDec :=
  satDec_polyManyOneRed_longestPath

-- With SAT NP-hard, LONGEST PATH is NP-hard.
example : Cslib.Complexity.NPHard longestPathDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    (fun A hA => Cslib.Complexity.CookLevin.Hardness.satDec_npHard A hA)
    satDec_polyManyOneRed_longestPath

-- The two-vertex path graph `0 - 1` with the new vertices `2` and `3`: the path `2, 0, 1, 3` has
-- the required three edges.
example : longestPathDec (bitEncode ((4, [(0, 1), (2, 0), (0, 3), (2, 1), (1, 3)], 3, 2, 3) :
    LongestPathInstance)) = true := by
  simp only [longestPathDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [2, 0, 1, 3], by decide, by simp, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  rcases j with _ | _ | _ | j
  · decide +revert
  · decide +revert
  · decide +revert
  · omega

-- The instance without vertices, the image of every malformed input, is rejected.
example : longestPathDec (bitEncode ((0, [], 0, 0, 0) : LongestPathInstance)) = false := by
  simp [longestPathDec, bitDecode_bitEncode, WellFormed]

end CSLibExtTest.Complexity.NPComplete.LongestPathHardness
