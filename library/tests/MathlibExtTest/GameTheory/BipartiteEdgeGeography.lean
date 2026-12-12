/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BipartiteEdgeGeography
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Edge geography: parity dependence, a winning deletion, and revisiting vertices -/

open MathlibExt.GameTheory.BipartiteEdgeGeography MetaMathlibExt.SpragueGrundy Matrix Submodule

private def board : Matrix (Fin 4) (Fin 3) (ZMod 2) := !![1,1,0; 0,1,1; 1,0,1; 0,0,1]

-- No two rows coincide. Row 0 nevertheless loses: it is the sum of rows 1 and 2.
example : IsP (game board (.inl 0)) (board, .inl 0) := by
  apply (losing_iff_in_other_span board (.inl 0)).1.mpr
  change InOtherSpan board.row 0
  have h : board.row 0 = board.row 1 + board.row 2 := by decide
  unfold InOtherSpan
  rw [h]
  apply add_mem
  · exact subset_span ⟨⟨1, by decide⟩, rfl⟩
  · exact subset_span ⟨⟨2, by decide⟩, rfl⟩

-- The all-ones vector solves A x = e₃. The witness must select column 2, which is still
-- nonzero after the deletion; its dependence, not absence of a move, makes it lose.
example : ¬ IsP (game board (.inl 3)) (board, .inl 3) ∧
    let B := eraseEdge board 3 2
    (B, Sum.inr 2) ∈ moves board (.inl 3) ∧
      IsP (game B (.inr 2)) (B, .inr 2) ∧ (moves B (.inr 2)).Nonempty := by
  have hx : board *ᵥ (1 : Fin 3 → ZMod 2) = Pi.single (3 : Fin 4) 1 := by decide
  obtain ⟨j, he, _, hdep⟩ := edge_of_unit_solution board 3 1 hx
  have ej : j = 2 := (show ∀ k, board 3 k = 1 → k = 2 by decide) j he
  subst j
  let B := eraseEdge board 3 2
  have hp := (losing_iff_in_other_span B (.inr 2)).1.mpr hdep
  have hn := (row_outside_span_iff_solvable board 3).mpr ⟨_, hx⟩
  refine ⟨fun h => hn ((losing_iff_in_other_span board (.inl 3)).1.mp h), by decide, hp, ?_⟩
  exact ⟨(eraseEdge B 1 2, .inl 1), by decide⟩

-- Four successive traversals of a four-cycle can return to the original row, now isolated.
example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun _ _ => 1
    let B := eraseEdge A 0 0
    let C := eraseEdge B 1 0
    let D := eraseEdge C 1 1
    let E := eraseEdge D 0 1
    (B, Sum.inr 0) ∈ moves A (.inl 0) ∧ (C, Sum.inl 1) ∈ moves B (.inr 0) ∧
      (D, Sum.inr 1) ∈ moves C (.inl 1) ∧ (E, Sum.inl 0) ∈ moves D (.inr 1) ∧
      moves E (.inl 0) = ∅ := by decide
