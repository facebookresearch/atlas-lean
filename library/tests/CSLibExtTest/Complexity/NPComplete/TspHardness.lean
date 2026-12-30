/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TspHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to TRAVELING SALESPERSON (SYMMETRIC): tests

The map from graphs sends the path `0 - 1 - 2` to the instance with weight `1` along its edges,
`2` between the other two cities and the bound `4`, a yes-instance; it sends malformed graphs, and
graphs with more vertices than the size guard admits, to the malformed instance `(0, [], 0)`.
A further no-instance with weights `2` only, and NP-hardness from the reduction, complete the
tests.
-/

namespace CSLibExtTest.Complexity.NPComplete.TspHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete Tsp
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance)
open Cslib.Complexity

-- The image of the path `0 - 1 - 2`: weight `1` along the edges, `2` between `0` and `2`, and the
-- bound `n + 1 = 4`.
example : toTsp (3, [(0, 1), (1, 2)]) = (3, [[0, 1, 2], [1, 0, 1], [2, 1, 0]], 4) := by
  decide +kernel

-- The image of the path is a yes-instance: the tour `0, 1, 2` has weight `1 + 1 + 2 = 4`.
example : tspDec (bitEncode ((3, [[0, 1, 2], [1, 0, 1], [2, 1, 0]], 4) : TspInstance)) = true := by
  simp only [tspDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [0, 1, 2], by decide, rfl, by decide, by decide⟩

-- Two isolated vertices have more vertices than the size guard admits: no edge has an end, so the
-- graph goes to the malformed instance.
example : toTsp (2, []) = (0, [], 0) := by decide +kernel

-- A self-loop makes the graph malformed, and so does a repeated edge.
example : toTsp (3, [(0, 0), (1, 2)]) = (0, [], 0) := by decide +kernel

example : toTsp (3, [(0, 1), (1, 0), (1, 2)]) = (0, [], 0) := by decide +kernel

-- A bit string that is not the encoding of a graph goes to the malformed instance too.
example : reduce [true] = bitEncode ((0, [], 0) : TspInstance) := by decide +kernel

-- A no-instance of TRAVELING SALESPERSON with weights `2` only: both legs of every tour weigh `2`,
-- so every tour has weight `4 > 3`. This is a fact about the problem, not an image of the
-- reduction, which sends the graph `(2, [])` to the malformed instance.
example : tspDec (bitEncode ((2, [[0, 2], [2, 0]], 3) : TspInstance)) = false := by
  simp only [tspDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨tour, hnd, hlen, hall, hle⟩
  match tour, hlen, hnd, hall, hle with
  | [a, b], _, hnd, hall, hle =>
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
    rcases h0 with rfl | rfl <;> rcases h1 with h | h <;> (try subst h) <;>
      first | exact absurd hle (by decide) | simp at h

-- SAT reduces to TRAVELING SALESPERSON, so the problem is NP-hard.
example : NPHard tspDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_tsp

end CSLibExtTest.Complexity.NPComplete.TspHardness
