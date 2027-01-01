/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Translate

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Tile

example (rs : List Tile.Run) (f : Tile.Run → Bool) (a : Point → Point → Bool) :
    Colored (rs ++ rs) (fun _ => false) f a ↔ Colored rs (fun _ => false) f a := by
  rw [colored_append (fun _ _ _ => rfl), and_self]
