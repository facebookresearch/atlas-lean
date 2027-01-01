/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EndpointMapMultigraph.BallGrowing
import Mathlib.Tactic.NormNum

/-! # Tests for ball growing in finite multigraphs -/

open EndpointMapMultigraph Finset

namespace MathlibExtTest.Combinatorics.EndpointMapMultigraph.BallGrowing

-- On the single edge `0 — 1`, the ball of radius zero is the centre, even outside `U`.
example (U : Finset (Fin 2)) : ball (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) U 1 0 = {1} :=
  rfl

-- The ball of radius one around `0` reaches both vertices.
example : ball (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) univ 0 1 = univ := by
  decide

-- Grown inside `{0}`, the ball around `0` never reaches `1`.
example : ball (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) {0} 0 3 = {0} := by
  decide

-- The edge leaves `{0}` inside the whole vertex set, and is no inner edge of `{0}`.
example : boundaryEdges (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) univ {0} = univ ∧
    innerEdges (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) {0} = ∅ := by
  decide

-- Two parallel edges `0 — 1` and a loop at `1`: both parallel edges leave `{1}`, the loop
-- does not, and all three edges are inner edges of the whole vertex set.
example : boundaryEdges ![(0 : Fin 2), 0, 1] ![1, 1, 1] univ {1} = {0, 1} ∧
    innerEdges ![(0 : Fin 2), 0, 1] ![1, 1, 1] univ = univ := by
  decide

-- A loop never leaves a set: its cut is empty.
example : cut (fun _ : Unit => (0 : Fin 2)) (fun _ => 0) {0} = ∅ := by
  rw [← boundaryEdges_univ]
  decide

-- With `ε |E| < 1` no edge is cut: some part of the partition holds both ends of the edge.
example : ∃ Parts : Finset (Finset (Fin 2)),
    IsBallPartition (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) univ 1 Parts ∧
      ∃ B ∈ Parts, (0 : Fin 2) ∈ B ∧ (1 : Fin 2) ∈ B := by
  obtain ⟨Parts, hP, hcut⟩ := exists_ball_partition_univ
    (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) (by norm_num : (0 : ℝ) < 1 / 2) (R := 1)
    (by norm_num)
  refine ⟨Parts, hP, ?_⟩
  by_contra h
  have hall : crossingEdges (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) univ Parts = univ := by
    ext e
    simp only [crossingEdges, innerEdges, mem_filter, mem_univ, true_and, iff_true]
    exact fun B hB hB01 => h ⟨B, hB, hB01⟩
  rw [hall] at hcut
  norm_num at hcut

end MathlibExtTest.Combinatorics.EndpointMapMultigraph.BallGrowing
