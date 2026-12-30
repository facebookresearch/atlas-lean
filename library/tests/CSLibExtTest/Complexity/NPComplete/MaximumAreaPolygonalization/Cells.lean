/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Cells

/-!
# Signed and absent literals in a padded array

Each pair of consecutive bits represents one slot. A column carries
the same variable down all rows.
-/

open MetaMathlibExt.Complexity.NPComplete
open MaximumAreaPolygonalization.Cells
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
open Cslib.Complexity.DenseSAT

-- One negative literal, followed by a row that needs the second column.
example : CubicTile.GridSat 2 2 [false, true, false, false, true, false, true, false] := by
  let φ : CNF := [[some false], [some true, some true]]
  change CubicTile.GridSat φ.length 2 (paddedBits 2 φ)
  apply (CubicTile.gridSat_paddedBits_iff (by simp [φ])).mpr
  refine ⟨[false, true], ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨0, false, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hc
    exact ⟨1, true, rfl, rfl⟩

-- Opposite signs on a single variable in two unit clauses.
example : ¬CubicTile.GridSat 2 1 [true, false, false, true] := by
  let φ : CNF := [[some true], [some false]]
  change ¬CubicTile.GridSat φ.length 1 (paddedBits 1 φ)
  rw [CubicTile.gridSat_paddedBits_iff (by simp [φ])]
  rintro ⟨a, ha⟩
  obtain ⟨j, b, hj, hb⟩ := ha _ List.mem_cons_self
  obtain ⟨k, c, hk, hc⟩ := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
  cases j <;> cases k <;> simp_all

-- The empty word is replaced with the solvable positive one-cell board.
example : normalize [] = encode 1 1 [true, false] := rfl

-- No clause and a single empty clause have different answers.
example : CubicTile.GridSat 0 0 [] := by
  exact (CubicTile.gridSat_paddedBits_iff (φ := []) (n := 0) (by simp)).mpr ⟨[], by simp [cnfSat]⟩

example : ¬CubicTile.GridSat 1 1 [false, false] := by
  change ¬CubicTile.GridSat ([[]] : CNF).length 1 (paddedBits 1 [[]])
  rw [CubicTile.gridSat_paddedBits_iff (by simp)]
  simp [cnfSat, clauseSat]
