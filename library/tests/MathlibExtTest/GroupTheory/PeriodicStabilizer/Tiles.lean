/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Tiles

/-! A bigon with a nontrivial twist can be made trivial by retwisting. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {G H : Type} [Group G] [Group H] (j : Bool → H →* G)
    (S : Bool → G → G → G → G → Prop) (a : H) (i : Bool) :
    Tile j S i 1 [1] := by
  simpa using (Tile.two (j := j) (S := S) i a).retwist a⁻¹
