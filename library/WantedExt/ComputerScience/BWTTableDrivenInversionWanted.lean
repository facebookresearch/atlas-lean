/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Indexing.BWT
public import CSLibExt.Bioinformatics.Indexing.CyclicBWT
public import MathlibExt.Combinatorics.Words.PrimitiveWord

/-!
# Table-driven inversion of the Burrows–Wheeler transform of a primitive word

The Burrows–Wheeler matrix here has no sentinel: its rows are the sorted cyclic rotations of a
primitive word `w` (`cyclicRows`), the transform is its last column `L` (`cyclicBwt`) and `I` is
the row holding `w` (`cyclicIndex`). The wanted statement says that the LF-mapping computed from
`L` alone (`lf`, on `L` with its letters lifted to `WithBot`) reads `w` backwards from row `I`.

## References

* [M. Burrows and D. J. Wheeler, *A block-sorting lossless data compression algorithm*
  (§2, Algorithm D, and §4.2)][burrows1994blocksorting] (not read; unverified)
* [M. Crochemore, J. Désarménien and D. Perrin, *A note on the Burrows–Wheeler transformation*
  (§§2–3)][crochemore2005bwt] (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.BWT

/-- **Table-driven inversion of the Burrows–Wheeler transform of a primitive word.** Let `w` be a
primitive word (`MetaMathlibExt.IsPrimitiveWord`: nonempty and not a proper power) of length `n`
over a linearly ordered alphabet. Its `n` cyclic rotations `w.rotate i`, `i < n`, are then
pairwise distinct (stated by `MetaMathlibExt.isPrimitiveWord_iff_nodup_cyclicPermutations`, not
by this declaration). Let `L = cyclicBwt w` be the last column of the matrix of these rotations
sorted in lexicographic order, and `I = cyclicIndex w` the row of that matrix that holds `w`. For
a row `r < n`, let `C[L[r]]` be the number of letters of `L` smaller than `L[r]`, let `P[r]` be
the number of occurrences of `L[r]` among `L[0], …, L[r - 1]`, and let `T(r) = C[L[r]] + P[r]`.
Then for every `i < n`, `T^i(I)` is a row of the matrix and `w[n - 1 - i] = L[T^i(I)]`.

In Lean, `T` is `lf` applied to `L` with its letters lifted to `WithBot α`. The lift keeps the
order of the letters and adds no `⊥`, so at every row `r < n` this is `C[L[r]] + P[r]`.
Rows and positions are zero-based.

Source: [M. Burrows and D. J. Wheeler, *A block-sorting lossless data compression algorithm*
(§2, Algorithm D, and §4.2)][burrows1994blocksorting] (not read; unverified) for the matrix of
sorted rotations, its last column `L` and row index `I`, the vector `T` built from `C` and `P`,
and the recovery `w[n - 1 - i] = L[T^i(I)]`; [M. Crochemore, J. Désarménien and D. Perrin, *A note
on the Burrows–Wheeler transformation* (§§2–3)][crochemore2005bwt] (not read; unverified) for the
setting of a primitive word, whose cyclic rotations are distinct, and the inversion of the
transform by a permutation of its rows. -/
theorem_wanted getElem?_cyclicBwt_lf_iterate_cyclicIndex {α : Type*} [LinearOrder α]
    (w : List α) (hw : MetaMathlibExt.IsPrimitiveWord w) :
    ∀ i < w.length,
      (cyclicBwt w)[(lf ((cyclicBwt w).map ((↑) : α → WithBot α)))^[i] (cyclicIndex w)]? =
        w[w.length - 1 - i]?

end Cslib.Bioinformatics.Indexing.BWT
