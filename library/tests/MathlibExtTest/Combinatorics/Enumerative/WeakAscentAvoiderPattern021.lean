/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern021

/-!
# Tests for weak ascent sequences that avoid `021`

The recursion gives the numbers of paths of small length, and the path identities give statements
about avoiding weak ascent sequences of every length.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderPattern021

open MetaMathlibExt WeakAscentProfile
open AscentProfile (flagsOf)

example : (List.range 7).map (zeros021 (forbid [21, 120, 201, 210]) · 1) =
      [1, 2, 6, 20, 69, 242, 859] ∧
    (List.range 7).map (paths (forbid [21, 120, 201, 210]) · start) =
      [1, 2, 6, 20, 69, 242, 859] := by
  decide +kernel

example (n : ℕ) :
    (weakAscentAvoiders {[0, 2, 1], [1, 0, 0], [1, 2, 0], [2, 0, 1], [2, 1, 0]} (n + 1)).ncard =
      (weakAscentAvoiders {[0, 2, 1], [1, 0, 1], [1, 2, 0], [2, 0, 1], [2, 1, 0]}
        (n + 1)).ncard := by
  rw [ncard_weakAscentAvoiders (by decide), ncard_weakAscentAvoiders (by decide)]
  have h := (paths_021_eq n).2.2.2.2.2
  exact h.1.trans h.2.symm

example : (List.range 8).map (paths (forbid [11, 21, 101, 110, 120, 201, 210]) · start) =
    [1, 2, 5, 12, 28, 64, 144, 320] := by
  decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderPattern021
