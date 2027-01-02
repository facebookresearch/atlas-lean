/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Positions

/-!
# Signs and boundary occurrences
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Positions

example : square (seat false false 84) = (4, 85) := by decide +kernel

example : square (seat true true 84) = (4, 83) := by decide +kernel

example : label (select [true, false] ((0, 0) : Box 1 1) 98) = ((0, 0, .d), true) := by
  decide +kernel

example : ∀ i : Fin 107, active ([] : List Bool) (select [] ((0, 0) : Box 1 1) i) =
    decide (i.val < 99 ∨ i.val = 100 ∨ i.val = 102) := by
  intro i
  rw [active_select]
  revert i
  decide +kernel

example : ∀ i : Fin 107, active ([] : List Bool) (select [] ((1, 1) : Box 3 3) i) = true := by
  intro i
  rw [active_select]
  revert i
  decide +kernel
