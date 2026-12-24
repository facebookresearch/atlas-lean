/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to CONNECTED VERTEX COVER on planar graphs of maximum degree 4

The reduction maps a formula to a graph made of tiles with 16 vertices.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourHardness

open MetaMathlibExt.Complexity.NPComplete ConnectedVertexCoverPlanarMaxDegreeFour
open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin

-- For one variable and one clause, the left tile in the first row, here without the edge between
-- its vertices `0` and `8`, has 18 edges inside of the tile, two edges to the tile below and one
-- edge to the tile on the right.
example : edgesFrom 2 1 (fun _ _ => false) 0 0 =
    [(0, 1), (2, 3), (2, 4), (2, 12), (4, 5), (4, 6), (6, 7), (8, 9), (8, 10), (10, 11), (10, 14),
      (12, 13), (12, 14), (14, 15), (1, 2), (1, 8), (3, 4), (3, 12), (3, 32), (6, 32),
      (14, 22)] := by
  decide

-- The row above the last one is joined to the last row only by the vertices `3`.
example : (edgesFrom 2 0 (fun _ _ => false) 0 1).filter (fun e => 32 ≤ e.2) = [(19, 48)] := by
  decide

-- For two variables and no clause, all tiles of the first row are joined, but the last row consists
-- of one piece for every variable.
example : (∀ e ∈ [(14, 22), (30, 38), (46, 54), (78, 86), (110, 118)],
    e ∈ edges 4 0 fun _ _ => true) ∧ (94, 102) ∉ edges 4 0 fun _ _ => true := by
  decide

-- A tile has the edge between its vertices `0` and `8` only if the clause contains the literal.
example : (32, 40) ∈ edges 2 1 (fun _ s => s == 0) ∧ (48, 56) ∉ edges 2 1 (fun _ s => s == 0) := by
  decide

-- For one variable, every clause adds two tiles with 16 vertices, and the bound is half of the
-- number of vertices.
example : (inst 2 0 fun _ _ => true).1 = 64 ∧ (inst 2 3 fun _ _ => true).1 = 160 ∧
    (inst 2 3 fun _ _ => true).2.2 = 80 := by
  decide

-- For one variable, the clause `x` alone can be satisfied, but not together with the clause `¬x`.
example : ConnectedVertexCoverPlanarMaxDegreeFourFeasible (inst 2 1 fun i s => i != 1 || s == 0) :=
  (feasible_inst_iff (n := 1) (by decide) (by decide)).2
    ⟨fun _ => true, fun i hi => ⟨0, by decide, by simp [show i = 0 by omega], rfl⟩⟩

example : ¬ ConnectedVertexCoverPlanarMaxDegreeFourFeasible
    (inst 2 2 fun i s => i == 0 || i == 3 || s + 1 == i) := by
  rw [feasible_inst_iff (n := 1) (by decide) (by decide)]
  rintro ⟨α, hα⟩
  obtain ⟨s, -, h₁, h₂⟩ := hα 0 (by decide)
  obtain ⟨s', -, h₃, h₄⟩ := hα 1 (by decide)
  obtain rfl : s = 0 := by simpa using h₁
  obtain rfl : s' = 1 := by simpa using h₃
  simp_all [truth]

-- The formula `(x₀ ∨ ¬x₁) ∧ x₁` is mapped to a yes-instance. The formula `x₀ ∧ ¬x₀` and the empty
-- bit string, which encodes no formula, are mapped to no-instances.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    connectedVertexCoverPlanarMaxDegreeFourDec
      (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    connectedVertexCoverPlanarMaxDegreeFourDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    connectedVertexCoverPlanarMaxDegreeFourDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_connectedVertexCoverPlanarMaxDegreeFour
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).2 ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
    simp [CNFSat]
  · exact satDec_of_decodeCNF_eq_none rfl

example : NPHard connectedVertexCoverPlanarMaxDegreeFourDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_connectedVertexCoverPlanarMaxDegreeFour

end CSLibExtTest.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourHardness
