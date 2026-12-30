/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Slots

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Net Net.Track

example {A : Type} (N : Net A) (arms : Fin 3 → A)
    (h : ∀ j, arms (finRotate _ j) = N.sig (arms j)) :
    N.advance (mainSlot arms 11) = (arms 0, right) := by
  rw [← N.mainSlot_next h]
  rfl

example {A : Type} (N : Net A) (a : A) : N.gapSlot (N.sig.symm a) true 1 = (a, east) := by
  simp [gapSlot]
