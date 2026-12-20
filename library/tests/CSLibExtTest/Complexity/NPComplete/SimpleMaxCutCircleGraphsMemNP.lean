/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphsMemNP
meta import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphsMemNP
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for SIMPLE MAX CUT for circle graphs

Run the verifier on encoded instances and certificates. The input has one edge `(1, 0)` and
an isolated vertex `2`. The chord model needs rows only for the endpoints of the edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : simpleMaxCutCircleGraphsDec ∈ Cslib.Complexity.NP := simpleMaxCutCircleGraphs_mem_NP

private def input := bitEncode ((3, [(1, 0)], 1) : MaxCut.MaxCutInstance)

private def witness (rows : List (ℕ × ℕ × ℕ)) :=
  bitEncode (([(0, 1)], [(1, 0)], [(0, 1)], rows) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ))

-- The chords cross. The isolated vertex needs no row, but may have a disjoint chord.
#guard verify (input, witness [(1, 0, 2), (0, 1, 3)])
#guard verify (input, witness [(1, 0, 2), (0, 1, 3), (2, 4, 5)])

-- Nested chords cannot model the edge, and each endpoint needs a row.
#guard !verify (input, witness [(1, 0, 3), (0, 1, 2)])
#guard !verify (input, witness [(1, 0, 2)])

-- Sharing an endpoint or crossing the chord of a non-neighbor is forbidden.
#guard !verify (input, witness [(1, 0, 2), (0, 1, 3), (2, 3, 4)])
#guard !verify (input, witness [(1, 0, 2), (0, 1, 4), (2, 3, 5)])

-- A zero bound fails even with exactly zero edges selected.
#guard !verify (bitEncode ((3, [(1, 0)], 0) : MaxCut.MaxCutInstance),
  bitEncode (([(0, 1)], [], [], [(1, 0, 2), (0, 1, 3)]) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)))

-- Neither a missing certificate nor a missing instance decodes.
#guard !verify (input, [])
#guard !verify ([], witness [(1, 0, 2), (0, 1, 3)])

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs
