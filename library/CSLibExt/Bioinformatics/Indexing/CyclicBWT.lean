/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Sort

/-!
# The Burrows–Wheeler transform of a word without a sentinel

Here the Burrows–Wheeler matrix of a word `w` of length `n` is the list of its `n` cyclic
rotations `w.rotate 0, …, w.rotate (n - 1)`, sorted lexicographically (`cyclicRows`). The
transform is the last column `L` of that matrix (`cyclicBwt`), and the row index `I` is the
row of the matrix that holds `w` itself (`cyclicIndex`). No sentinel is appended, unlike
`Cslib.Bioinformatics.Indexing.BWT.bwt`.

## References

* [M. Burrows and D. J. Wheeler, *A block-sorting lossless data compression algorithm*
  (§2)][burrows1994blocksorting] (not read; unverified)
* [M. Crochemore, J. Désarménien and D. Perrin, *A note on the Burrows–Wheeler transformation*
  (§2)][crochemore2005bwt] (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.BWT

/-- The rows of the Burrows–Wheeler matrix of a word `w` without a sentinel: the `|w|` cyclic
rotations `w.rotate i`, `i < |w|`, sorted in lexicographic order, one row for each `i` (equal
rotations give equal rows). The empty word has no rows.

Source: [M. Burrows and D. J. Wheeler, *A block-sorting lossless data compression algorithm*
(§2)][burrows1994blocksorting] (not read; unverified). -/
def cyclicRows {α : Type*} [LinearOrder α] (w : List α) : List (List α) :=
  ((List.range w.length).map w.rotate).mergeSort fun u v => decide (u ≤ v)

/-- The Burrows–Wheeler transform of a word `w` without a sentinel: the last column `L` of the
matrix `cyclicRows w`, whose entry `L[r]` is the last letter of row `r` (read with
`List.getLast?`; every row of a nonempty word is nonempty, and the empty word has no rows).

Source: [M. Burrows and D. J. Wheeler, *A block-sorting lossless data compression algorithm*
(§2)][burrows1994blocksorting] (not read; unverified). -/
def cyclicBwt {α : Type*} [LinearOrder α] (w : List α) : List α :=
  (cyclicRows w).filterMap List.getLast?

/-- The row index of a word `w` in its Burrows–Wheeler matrix without a sentinel: the first row
`I` of `cyclicRows w` that equals `w`. It is `0` for the empty word, whose matrix has no rows.

Source: [M. Burrows and D. J. Wheeler, *A block-sorting lossless data compression algorithm*
(§2)][burrows1994blocksorting] (not read; unverified). -/
def cyclicIndex {α : Type*} [LinearOrder α] (w : List α) : ℕ :=
  (cyclicRows w).idxOf w

end Cslib.Bioinformatics.Indexing.BWT
