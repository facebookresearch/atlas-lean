/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern011

/-!
# Tests for weak ascent sequences that avoid `011`, `100` and `201`

The recursion and the system with one counter give the numbers of paths of small length.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderPattern011

open MetaMathlibExt WeakAscentProfile

example : (List.range 7).map (zerosFall (forbid [11, 100, 101, 110, 201]) · 1) =
      [1, 2, 5, 13, 35, 97, 275] ∧
    (List.range 7).map (paths (forbid [11, 100, 101, 110, 201]) · start) =
      [1, 2, 5, 13, 35, 97, 275] := by
  decide +kernel

example : (List.range 7).map (grow ruleFall none · 0) = [1, 2, 5, 13, 34, 89, 233] ∧
    (List.range 7).map (paths (forbid [11, 100, 101, 110, 201, 210]) · start) =
      [1, 2, 5, 13, 34, 89, 233] := by
  decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderPattern011
