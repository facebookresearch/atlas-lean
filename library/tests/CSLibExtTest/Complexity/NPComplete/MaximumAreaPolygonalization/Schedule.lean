/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Schedule

/-!
# Local triples, seam connections and pins
-/

open MetaMathlibExt.Complexity.NPComplete
open MaximumAreaPolygonalization
open Schedule Slot Positions

example : tour turn 0 = [0, 2, 1] := by decide +kernel
example : tour turn 14 = [14, 15, 16] := by decide +kernel
example : tour turn 98 = [98, 98, 98] := by decide +kernel

example : step (((0, 0), east false) : Entry 1 2) = ((0, 1), west false) := rfl
example : step (((1, 1), north true) : Entry 2 2) = ((0, 1), south true) := rfl
example : step (((0, 0), west true) : Entry 1 1) = ((0, 0), west true) := rfl
example : ¬Used (((0, 0), west false) : Entry 1 1) := by simp [Used]

example {m k : ℕ} (b : List Bool) (hk : 0 < k) :
    Incidence.Satisfied (@Positions.next m k) (disks b) ↔ CubicTile.GridSat m k b :=
  (labels b hk).satisfied_iff hk
