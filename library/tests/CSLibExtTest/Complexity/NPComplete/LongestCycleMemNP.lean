/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LongestCycleMemNP

/-!
# LONGEST CYCLE NP membership tests

The tests run the check of the module on the square `0, 1, 2, 3` with the chord `(0, 2)`. The
check passes the square, in both directions, and the triangle `0, 1, 2` that the chord closes; it
fails the square against the bound five, a list that repeats a vertex, a list with two consecutive
vertices that are not joined, a list with a vertex out of range, a list of two vertices, and an
instance whose edge list has a loop. A triangle among a million vertices, most of them isolated,
passes with its three vertices. On raw strings, the check fails a certificate with a frame that is
not the canonical form of its number and a canonical certificate that repeats a vertex, whatever the
instance, and passes the canonical encoding of the square.
-/

namespace CSLibExtTest.Complexity.NPComplete.LongestCycleMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LongestCycle

/-- The square `0, 1, 2, 3` with the chord `(0, 2)` and the bound `K`. -/
private abbrev square (K : ℕ) : LongestCycleInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], K)

-- The square, in both directions, and the triangle `0, 1, 2`, which uses the chord.
example : check (square 4) [0, 1, 2, 3] = true := by decide

example : check (square 4) [3, 2, 1, 0] = true := by decide

example : check (square 3) [0, 1, 2] = true := by decide

-- So the square has a simple cycle with four vertices.
example : LongestCycleFeasible (square 4) := (check_sound (c := [0, 1, 2, 3]) (by decide)).2

-- Five vertices are more than the square has, `0` and `1` repeat, `1` and `3` are not joined, `4`
-- is no vertex, and two vertices make no cycle.
example : check (square 5) [0, 1, 2, 3] = false := by decide

example : check (square 3) [0, 1, 0, 1] = false := by decide

example : check (square 3) [0, 2, 1, 3] = false := by decide

example : check (square 3) [0, 1, 4] = false := by decide

example : check (square 2) [0, 1] = false := by decide

-- The loop `(1, 1)` makes the instance malformed.
example : check ((3, [(0, 1), (1, 1), (1, 2), (2, 0)], 3) : LongestCycleInstance) [0, 1, 2] =
    false := by decide

-- A triangle among a million vertices: the certificate lists its three vertices only.
example : check ((1000000, [(3, 500000), (500000, 999999), (999999, 3)], 3) :
    LongestCycleInstance) [3, 500000, 999999] = true := by decide

-- The frames `[]`, `[true]`, `[false]` and `[true, true]` decode to `0`, `1`, `2` and `3`, but the
-- canonical form of `2` is `[false, true]`, so the raw check fails, whatever the instance.
example (x : List Bool) :
    checkRaw x (delimit [] ++ delimit [true] ++ delimit [false] ++ delimit [true, true]) = false :=
  rfl

-- The canonical frames of `0, 1, 2, 1` repeat the frame of `1`.
example (x : List Bool) :
    checkRaw x (delimit [] ++ delimit [true] ++ delimit [false, true] ++ delimit [true]) = false :=
  rfl

-- The canonical encoding of the square passes the raw check on the encoded instance.
example : checkRaw (bitEncode (square 4)) (bitEncode ([0, 1, 2, 3] : List ℕ)) = true :=
  (checkRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mpr ⟨rfl, by decide⟩

end CSLibExtTest.Complexity.NPComplete.LongestCycleMemNP
