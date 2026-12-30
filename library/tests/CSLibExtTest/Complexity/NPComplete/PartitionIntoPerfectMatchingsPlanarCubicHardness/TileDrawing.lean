/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.TileDrawing

/-! # Outgoing edges of a crossing are separated -/

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Drawing

example : Apart (0, 80) (0, 120) (80, 0) (120, 0) :=
  Tile.apart (Tile.up (g := .cross) (by decide)) (Tile.across (g := .cross) (by decide))
    (by decide)
