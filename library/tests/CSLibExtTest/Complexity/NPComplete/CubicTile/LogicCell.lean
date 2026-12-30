/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.LogicCell

open MetaMathlibExt.Complexity.NPComplete.CubicTile
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

example : Cell true true false false true false :=
  (cell_iff ..).mpr ⟨rfl, rfl⟩

example : ¬Cell false false false true true true := by
  rw [cell_iff]
  decide

-- The same column cannot simultaneously satisfy a positive and a negative unit clause.
example : ¬GridSat 2 1 [true, false, false, true] := by
  rintro h
  obtain ⟨a, ha⟩ := (gridSat_iff ..).mp h
  obtain ⟨j, hj, hp⟩ := ha 0 (by decide)
  obtain ⟨k, hk, hn⟩ := ha 1 (by decide)
  have : j = 0 := by omega
  subst j
  have : k = 0 := by omega
  subst k
  cases e : a 0 <;> rw [e] at hp hn <;> contradiction

example : ∃ b, Wired 1 1 [true, false] b := by
  rw [← gridSat_iff_wired 1 1 (by decide), gridSat_iff]
  refine ⟨fun _ => true, fun i hi => ⟨0, by decide, ?_⟩⟩
  have : i = 0 := by omega
  subst i
  rfl

example : ¬GridSat 1 0 (paddedBits 0 [[]]) := by
  simp [gridSat_iff]

example : GridSat 0 0 (paddedBits 0 []) := by
  rw [gridSat_iff]
  exact ⟨fun _ => false, by simp⟩
