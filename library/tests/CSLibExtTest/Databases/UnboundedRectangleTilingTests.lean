/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.UnboundedRectangleTiling
import Mathlib.Basic.Finite.Prod

/-!
# Tests for unbounded rectangle tiling
-/

namespace Cslib.Databases.RectangleTilingSystem.Tests

-- Even at width one, both border conditions apply to every row.
example (S : RectangleTilingSystem) {h : ℕ} (f : Fin 1 → Fin (h + 1) → S.Tile) :
    ¬ S.IsTiling f := by
  rintro ⟨_, _, border, _, _⟩
  exact Set.disjoint_left.mp S.disjoint (border 0).1 (border 0).2

-- The same cell must meet both endpoint conditions at height one.
example (S : RectangleTilingSystem) {w : ℕ} (f : Fin (w + 1) → Fin 1 → S.Tile)
    (hf : S.IsTiling f) : S.start = S.finish :=
  hf.1.symm.trans hf.2.1

-- An empty border is allowed as input, but no choice of dimensions can avoid it.
example (S : RectangleTilingSystem) (hl : S.left = ∅) : ¬ S.UnboundedTiling := by
  rintro ⟨w, h, f, _, _, border, _, _⟩
  have hmem := (border 0).1
  rw [hl] at hmem
  exact hmem

-- One row is possible even with no vertical transitions.
private def strip : RectangleTilingSystem where
  Tile := Bool
  left := {false}
  right := {true}
  disjoint := by simp
  horizontal a b := a = false ∧ b = true
  vertical _ _ := False
  start := false
  finish := false

example : strip.UnboundedTiling := by
  refine ⟨1, 0, fun j _ => j == 1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_, fun _ i => i.elim0⟩
  intro j _
  rw [Subsingleton.elim j 0]
  exact ⟨rfl, rfl⟩

-- Asymmetric relations distinguish the two directions. The finish is below the start,
-- not at the opposite corner.
private def square : RectangleTilingSystem where
  Tile := Fin 2 × Fin 2
  left := {t | t.1 = 0}
  right := {t | t.1 = 1}
  disjoint := by
    have ne : (0 : Fin 2) ≠ 1 := by decide
    exact Set.disjoint_left.mpr fun _ hl hr => ne (hl.symm.trans hr)
  horizontal a b := a.1 < b.1 ∧ a.2 = b.2
  vertical a b := a.2 < b.2 ∧ a.1 = b.1
  start := (0, 0)
  finish := (0, 1)

example : square.UnboundedTiling := by
  refine ⟨1, 1, fun j i => (j, i), rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · exact fun j _ => ⟨Nat.lt_succ_self j.val, rfl⟩
  · exact fun _ i => ⟨Nat.lt_succ_self i.val, rfl⟩

-- Removing either permitted direction rules out this particular arrangement.
example : ¬ ({ square with horizontal := fun _ _ => False } : RectangleTilingSystem).IsTiling
    (fun (j i : Fin 2) => (j, i)) :=
  fun hf => hf.2.2.2.1 0 0

example : ¬ ({ square with vertical := fun _ _ => False } : RectangleTilingSystem).IsTiling
    (fun (j i : Fin 2) => (j, i)) :=
  fun hf => hf.2.2.2.2 0 0

end Cslib.Databases.RectangleTilingSystem.Tests
