/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaxNTimesCoverageMemNP

/-!
# MAXIMUM n-TIMES COVERAGE belongs to NP: tests

The theorem in the form stated for the problem and the check on small instances, both directly
and after decoding an encoded instance-certificate pair.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxNTimesCoverageMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxNTimesCoverage

-- The theorem, in the form stated for the problem.
example : maxNTimesCoverageDec ∈ Cslib.Complexity.NP :=
  maxNTimesCoverage_mem_NP

-- Three overlays on two elements of weights `5` and `3`, coverage `n = 2`, at most `k` overlays
-- and threshold `τ`.
private abbrev inst (k τ : ℕ) : Instance := (2, [[1, 0], [1, 1], [0, 1]], [5, 3], k, τ)

-- The first two overlays cover element `0` twice, so they cover weight `5` twice.
private abbrev firstTwo : Certificate :=
  ([true, true, false], 2, [0], [[1, 1, 0]], [2], [5], 5)

example : check (inst 2 5) firstTwo = true := by decide

-- The threshold `6` is not reached.
example : check (inst 2 6) firstTwo = false := by decide

-- Two overlays are more than `k = 1`.
example : check (inst 1 5) firstTwo = false := by decide

-- An element listed twice does not count twice.
example : check (inst 2 10)
    ([true, true, false], 2, [0, 0], [[1, 1, 0], [1, 1, 0]], [2, 2], [5, 5], 10) = false := by
  decide

-- A column that is not the element's column.
example : check (inst 2 5) ([true, true, false], 2, [0], [[1, 0, 0]], [1], [5], 5) = false := by
  decide

-- A row with a missing entry makes the instance malformed.
example : check (2, [[1], [1, 1]], [5, 3], 2, 5) ([true, true], 2, [0], [[1, 1]], [2], [5], 5) =
    false := by
  decide

-- All three overlays cover both elements twice, but listing just the first suffices.
example : check (inst 3 5) ([true, true, true], 3, [0], [[1, 1, 0]], [2], [5], 5) = true := by
  decide

-- Decode the pair before running the typed check.
example : (bitDecode (α := Instance × Certificate) (bitEncode (inst 2 5, firstTwo))).elim false
    (fun z => check z.1 z.2) = true := by
  rw [bitDecode_bitEncode]
  decide

example : (bitDecode (α := Instance × Certificate) (bitEncode (inst 2 6, firstTwo))).elim false
    (fun z => check z.1 z.2) = false := by
  rw [bitDecode_bitEncode]
  decide

end CSLibExtTest.Complexity.NPComplete.MaxNTimesCoverageMemNP
