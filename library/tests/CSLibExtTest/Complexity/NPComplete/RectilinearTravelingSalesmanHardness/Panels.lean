/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Panels

/-! # Tests for global arm labels -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

private def tile (_ : Unit) : Tile := ⟨(1, 3), 1, .wne⟩

private def panel : Panels Unit (Ports tile) where
  tile := tile
  unique := Function.injective_of_subsingleton _
  label := Equiv.refl _

private def east : (tile ()).shape.Arm := ⟨2, by decide⟩

example : panel.dir ⟨(), east⟩ = 2 := by decide

-- The center wraps around from the last arm on the same tile.
example : panel.order (panel.label ⟨(), east⟩) = panel.label ⟨(), ⟨0, by decide⟩⟩ :=
  panel.order_label () east

example : (panel.piece (⟨(), east⟩, 0) (some true)).tip false =
    lane (1, 3) 2 9 := panel.spoke_out _ true

example (k : Fin 5) : (panel.piece (⟨(), east⟩, k) none).Valid :=
  panel.valid _ _
