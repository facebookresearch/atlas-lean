/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Collect

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- If `Hot B 0 4 3` and `Fits B` hold and color seven is absent, there is a play of
`[tile 2 4, tile 7 2]` preserving `Fits`, adding cells only in `Strip 3`, and leaving color zero
ready in column three. -/
example (B : List PlacedCell) (h : Hot B 0 4 3) (hf : Fits B) (hn : Absent B 7) :
    ∃ C, Plays B [tile 2 4, tile 7 2] C ∧ Fits C ∧ Adds B C (Strip 3) ∧ Ready C 0 3 :=
  collect (.inr h) hf hn rfl rfl rfl
