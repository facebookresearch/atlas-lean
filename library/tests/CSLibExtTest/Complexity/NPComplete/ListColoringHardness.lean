/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ListColoringHardness

/-!
# Tests for the reduction from 3-COLOR to LIST COLORING

Check the reduction type, the palette scan and the graph conversion. The final example
checks decision preservation for the SAT stage on an undecodable input.
-/

namespace CSLibExtTest.Complexity.NPComplete.ListColoringHardness

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ListColoring

example : Cslib.Complexity.PolyManyOneRed col3Dec listColoringDec :=
  col3Dec_polyManyOneRed_listColoring

-- No vertices means no color lists, not a single empty list.
example : toLists (encodeE 0 []) = bitEncode ((0, [], []) : ListColoringInstance) := by
  rw [toLists_encodeE]
  rfl

-- All three edge occurrences, including the reversal, get their own three fresh vertices.
example : paletteScan none (encodeE 2 [(0, 1), (1, 0), (0, 1)]) =
    bitEncode (List.replicate 11 ([0, 1, 2] : List ℕ)) := by decide

-- A single edge creates a triangle and three further edges, with five lists in total.
example : toLists (encodeE 2 [(0, 1)]) = bitEncode
    ((5, [(0, 2), (0, 3), (2, 3), (4, 2), (4, 3), (4, 1)],
      List.replicate 5 [0, 1, 2]) : ListColoringInstance) := by
  rw [toLists_encodeE]
  rfl

example : listColoringDec (toLists (reduceCol [])) = false := by
  rw [← sat_toLists, satDec_eq_col3Dec_reduceCol]
  exact col3Dec_noCol

end CSLibExtTest.Complexity.NPComplete.ListColoringHardness
