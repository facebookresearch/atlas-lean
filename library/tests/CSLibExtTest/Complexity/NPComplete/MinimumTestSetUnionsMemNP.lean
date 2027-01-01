/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumTestSetUnionsMemNP

/-!
# MINIMUM TEST SET with unions of tests belongs to NP: tests

The theorem in the form stated for the problem; the check of certificates on small instances,
including tests that are equal as sets; and the verifier on encodings, including a list of
elements that writes a number in two ways.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumTestSetUnionsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSet (MinimumTestSetInstance)
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions

-- The theorem, in the form stated for the problem.
example : minimumTestSetUnionsDec ∈ Cslib.Complexity.NP :=
  minimumTestSetUnions_mem_NP

-- The tests `{0}`, `{1}` and `{2}` on `{0, 1, 2, 3}` with bound `K`, as in the tests of
-- `CSLibExt.Complexity.NPComplete.MinimumTestSetUnionsDefs`.
private abbrev three (K : ℕ) : MinimumTestSetInstance := (4, [[0], [1], [2]], K)

-- The rows of bits of tests that are distinct as sets.
private abbrev rows : List (List Bool) := [[true, false, false], [false, true, false],
  [false, false, true]]

-- The unions `{0} ∪ {1}` and `{0} ∪ {2}` distinguish every pair.
example : check (three 2) ([0, 1, 2, 3], rows, [[true, true, false], [true, false, true]]) =
    true := by decide

-- The elements may be listed in any order.
example : check (three 2) ([3, 1, 0, 2], rows, [[true, true, false], [true, false, true]]) =
    true := by decide

-- Two unions are too many for the bound `1`.
example : check (three 1) ([0, 1, 2, 3], rows, [[true, true, false], [true, false, true]]) =
    false := by decide

-- The first two masks separate every pair, but the third has only one bit for three tests.
example : check (three 3) ([0, 1, 2, 3], rows,
    [[true, true, false], [true, false, true], [true]]) = false := by decide

-- One union leaves the pair `2, 3` together.
example : check (three 2) ([0, 1, 2, 3], rows, [[true, true, false]]) = false := by decide

-- The list of elements must list every element.
example : check (three 2) ([0, 1, 2], rows, [[true, true, false], [true, false, true]]) =
    false := by decide

-- A row must match the tests: here it claims that `{0}` and `{1}` are equal as sets.
example : check (three 2) ([0, 1, 2, 3], [[true, true, false], [false, true, false],
    [false, false, true]], [[true, true, false], [true, false, true]]) = false := by decide

-- The tests `[0, 1]` and `[1, 0]` are equal as sets, so their rows have two `true` bits.
example : check ((2, [[0, 1], [1, 0]], 1) : MinimumTestSetInstance)
    ([0, 1], [[true, true], [true, true]], [[true, false]]) = false := by decide

-- Decode the pair and run `check` as in `mem_NP_of_polyRaw`.
private def checkEncoded (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumTestSetInstance × Certificate) (delimit p.1 ++ p.2)).elim false
    fun z => check z.1 z.2

example : checkEncoded (bitEncode (three 2), bitEncode (([0, 1, 2, 3], rows,
    [[true, true, false], [true, false, true]]) : Certificate)) = true := by
  decide +kernel

example : checkEncoded (bitEncode (three 1), bitEncode (([0, 1, 2, 3], rows,
    [[true, true, false], [true, false, true]]) : Certificate)) = false := by
  decide +kernel

-- The payload `[false]` decodes to `2`, whose canonical payload is `[false, true]`.
example : Computability.decodeNat [false] = 2 ∧ Computability.encodeNat 2 = [false, true] := by
  decide

-- The tests `{0}` and `{1}` on `{0, 1, 2}` with bound `2`, and a certificate whose list of
-- elements is written with the frames `elems`.
private abbrev twoTests : MinimumTestSetInstance := (3, [[0], [1]], 2)

private abbrev certWith (elems : List Bool) : List Bool :=
  delimit elems ++ bitEncode (([[true, false], [false, true]], [[true, false], [false, true]]) :
    List (List Bool) × List (List Bool))

-- The element `2` written as `[false]` is accepted.
example : checkEncoded (bitEncode twoTests,
    certWith (delimit [] ++ delimit [true] ++ delimit [false])) = true := by
  decide +kernel

-- The element `2` written both as `[false, true]` and as `[false]` counts as a repetition, so the
-- list, which misses `1`, is rejected.
example : checkEncoded (bitEncode twoTests,
    certWith (delimit [] ++ delimit [false, true] ++ delimit [false])) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.MinimumTestSetUnionsMemNP
