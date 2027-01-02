/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsMemNP

/-!
# CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP: tests

The theorem in the form stated for the problem; the check of certificates on small instances; and
the verifier on encoded instances and certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChinesePostmanMixedGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs

-- The theorem, in the form stated for the problem.
example : chinesePostmanMixedGraphsDec ∈ Cslib.Complexity.NP :=
  chinesePostmanMixedGraphs_mem_NP

-- The directed edge `0 → 1` of length `1` and the undirected edge `0 - 1` of length `2`, with
-- bound `B`. With the walk below, adapted from `mixed` and the walk of `mixed_feasible` in
-- `CSLibExtTest.Complexity.NPComplete.ChinesePostmanMixedGraphsDefs`, whose undirected edge has
-- length `1`.
private abbrev pair (B : ℕ) : ChinesePostmanMixedGraphsInstance := (2, [(0, 1, 1)], [(0, 1, 2)], B)

-- Along the directed edge and back along the undirected one, with step lengths `1, 2` and slack
-- `B - 3`.
private abbrev roundTrip (B : ℕ) : Certificate :=
  ([(true, 0, false), (false, 0, false)], [1, 2], B - 3)

example : check (pair 3) (roundTrip 3) = true := by decide

example : check (pair 5) (roundTrip 5) = true := by decide

-- The walk has length `3`, more than the bound `2`.
example : check (pair 2) (roundTrip 2) = false := by decide

-- A walk that misses the undirected edge and does not return.
example : check (pair 3) ([(true, 0, false)], [1], 2) = false := by decide

-- The walk closes within the bound, but traverses edge 0 twice and misses edge 1.
example : check (3, [], [(0, 1, 1), (1, 2, 1)], 2)
    ([(false, 0, true), (false, 0, false)], [1, 1], 0) = false := by decide

-- The undirected edge in the wrong direction: the second step does not start where the first ends.
example : check (pair 3) ([(true, 0, false), (false, 0, true)], [1, 2], 0) = false := by decide

-- Lengths that are not those of the steps.
example : check (pair 3) ([(true, 0, false), (false, 0, false)], [1, 1], 1) = false := by decide

-- An undirected edge and its reverse make the instance malformed, even with a covering walk.
example : check (2, [], [(0, 1, 1), (1, 0, 1)], 5)
    ([(false, 0, true), (false, 1, true)], [1, 1], 3) = false := by
  decide

-- With no edges, the empty walk passes.
example : check (1, [], [], 1) ([], [], 1) = true := by decide

-- Decode the pair and run the check as in `mem_NP_of_polyRaw`.
private def checkEncoded (x w : List Bool) : Bool :=
  (bitDecode (α := ChinesePostmanMixedGraphsInstance × Certificate) (delimit x ++ w)).elim
    false (fun z => check z.1 z.2)

example : checkEncoded (bitEncode (pair 3)) (bitEncode (roundTrip 3)) = true := by decide +kernel

example : checkEncoded (bitEncode (pair 2)) (bitEncode (roundTrip 2)) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ChinesePostmanMixedGraphsMemNP
