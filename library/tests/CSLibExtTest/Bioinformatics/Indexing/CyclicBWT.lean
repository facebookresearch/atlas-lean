/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Indexing.BWT
import CSLibExt.Bioinformatics.Indexing.CyclicBWT
meta import CSLibExt.Bioinformatics.Indexing.BWT
meta import CSLibExt.Bioinformatics.Indexing.CyclicBWT

/-! # Tests for the Burrows–Wheeler transform without a sentinel -/

namespace Cslib.Bioinformatics.Indexing.BWT

-- `banana` with `a = 1`, `b = 2`, `n = 3`: the rows are
-- `abanan, anaban, ananab, banana, nabana, nanaba`.
#guard cyclicRows ([2, 1, 3, 1, 3, 1] : List ℕ) =
  [[1, 2, 1, 3, 1, 3], [1, 3, 1, 2, 1, 3], [1, 3, 1, 3, 1, 2], [2, 1, 3, 1, 3, 1],
    [3, 1, 2, 1, 3, 1], [3, 1, 3, 1, 2, 1]]
#guard cyclicBwt ([2, 1, 3, 1, 3, 1] : List ℕ) = [3, 3, 2, 1, 1, 1]
#guard cyclicIndex ([2, 1, 3, 1, 3, 1] : List ℕ) = 3

-- A word whose first letter is its least: `w` is in row `0`.
#guard cyclicBwt ([1, 2, 2] : List ℕ) = [2, 2, 1]
#guard cyclicIndex ([1, 2, 2] : List ℕ) = 0

-- One letter: one row.
#guard cyclicRows ([7] : List ℕ) = [[7]]
#guard cyclicBwt ([7] : List ℕ) = [7]
#guard cyclicIndex ([7] : List ℕ) = 0

-- The empty word has no rows.
#guard cyclicRows ([] : List ℕ) = []
#guard cyclicBwt ([] : List ℕ) = []
#guard cyclicIndex ([] : List ℕ) = 0

-- A proper power keeps one row per rotation, with repeats.
#guard cyclicRows ([1, 2, 1, 2] : List ℕ) = [[1, 2, 1, 2], [1, 2, 1, 2], [2, 1, 2, 1], [2, 1, 2, 1]]
#guard cyclicBwt ([1, 2, 1, 2] : List ℕ) = [2, 2, 1, 1]
#guard cyclicIndex ([1, 2, 1, 2] : List ℕ) = 0

-- The LF-mapping of the lifted column, iterated from the row index, reads a primitive word
-- backwards.
private def readsBack (w : List ℕ) : Bool :=
  (List.range w.length).all fun i =>
    (cyclicBwt w)[(lf ((cyclicBwt w).map ((↑) : ℕ → WithBot ℕ)))^[i] (cyclicIndex w)]? ==
      w[w.length - 1 - i]?

#guard lf (([3, 3, 2, 1, 1, 1] : List ℕ).map ((↑) : ℕ → WithBot ℕ)) 0 = 4
#guard readsBack [2, 1, 3, 1, 3, 1]
#guard readsBack [1, 2, 2]
#guard readsBack [7]
#guard readsBack [3, 1, 4, 1, 5, 9, 2, 6]

end Cslib.Bioinformatics.Indexing.BWT
