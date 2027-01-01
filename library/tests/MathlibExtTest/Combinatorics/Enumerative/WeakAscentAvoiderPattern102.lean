/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern102

/-!
# Tests for weak ascent sequences that avoid `011`, `101`, `102`, `110` and `120`

The system with one counter gives the numbers of paths of small length.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderPattern102

open MetaMathlibExt WeakAscentProfile

example : (List.range 7).map (grow rule102 0 · 0) = [1, 2, 5, 12, 28, 64, 144] ∧
    (List.range 7).map (paths (forbid [11, 101, 102, 110, 120]) · start) =
      [1, 2, 5, 12, 28, 64, 144] := by
  decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderPattern102
