/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Program

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Crossing

-- The program with no literal still connects the two logical wires.
example (p : Point → Prop) (h : Tile.Run.Constant (panel none) p) (hp : p (12, 32)) :
    p (64, 0) ∧ p (64, 1087) := (connected none p h hp).2.2.2

-- Propagation stops at a disconnected segment.
example : (2, 1) ∉ Tile.Run.visit [⟨(0, 0), (1, 0)⟩, ⟨(1, 1), (2, 1)⟩] [(0, 0)] := by
  decide
