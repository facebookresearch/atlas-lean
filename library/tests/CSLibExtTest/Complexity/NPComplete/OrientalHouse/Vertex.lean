/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Vertex
import CSLibExt.Complexity.NPComplete.OrientalHouse.Slots

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Net

-- The actual arm order gives the successor at every main switch slot.
example {E : Type} [Finite E] (D : Drawing E) (x : D.circuit.Port) (h : D.circuit.kind x = false)
    (k : Fin (2 * (2 * (Tile.centers (D.template x).shape).length))) :
    mainSlot (D.arms x) (finRotate _ k) = D.circuit.expand.net.advance (mainSlot (D.arms x) k) := by
  apply mainSlot_next
  intro j
  rw [D.arms_next, h]
  rfl
