/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern101

/-!
# Tests for weak ascent sequences that avoid `011`, `101`, `110` and `201`

The recursion gives the numbers of paths of small length, which are Catalan numbers.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderPattern101

open MetaMathlibExt WeakAscentProfile

example : (List.range 7).map (rise · true 0 1) = [1, 2, 5, 14, 42, 132, 429] ∧
    (List.range 7).map (paths (forbid [11, 101, 110, 201]) · start) =
      [1, 2, 5, 14, 42, 132, 429] := by
  decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderPattern101
