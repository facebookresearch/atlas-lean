/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderEvaluation

/-!
# Tests for the evaluation of the numbers of weak ascent sequences

The function `counts` agrees with the numbers of paths and with known values: weak ascent sequences
without any restriction, and the Catalan numbers for the weakly increasing ones.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderEvaluation

open MetaMathlibExt WeakAscentProfile

example : counts (forbid []) 6 = [1, 2, 6, 23, 106, 567] := by decide +kernel

example : counts (forbid [10, 21, 100, 101]) 7 = [1, 2, 5, 14, 42, 132, 429] := by decide +kernel

example : counts (forbid [0, 12, 201]) 6 = [1, 2, 4, 5, 2, 1] := by decide +kernel

example : (List.range 6).map (paths (forbid [0, 12, 201]) · start) = [1, 2, 4, 5, 2, 1] := by
  decide +kernel

example : counts (forbid [0]) 0 = [] := by decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderEvaluation
