/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduces to 3-COLORABILITY on planar Hamiltonian graphs: tests

The cell of the grid is a crossover: its two wires take every pair of colors, and one extra edge
makes them equal or different. The tests also run the graph map on small edge lists and transfer
NP-hardness from SAT.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianHardness

open MetaMathlibExt.Complexity.NPComplete ThreeColorabilityPlanarHamiltonian
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary

-- A cell without extra edges has 24 edges: eighteen inside it and six to its two neighbors.
example : (cell true true true false false).length = 24 := by decide

-- Every pair of colors of the two wires extends to such a cell.
example : ∀ x y : Fin 3, paint x y x 0 = x ∧ paint x y x 11 = x ∧ paint x y x 5 = y ∧
    paint x y x 12 = y ∧ ∀ e ∈ cell true true true false false,
      paint x y x e.1 ≠ paint x y x e.2 := by
  decide +kernel

-- Without the edges to the cell below, the two ends of the horizontal wire can get different
-- colors. This is why the last row belongs to a dummy item.
private def broken (s : ℕ) : Fin 3 := [0, 1, 2, 1, 2, 0, 1, 2, 0, 1, 0, 2].getD s 0

example : (∀ e ∈ cell true true false false false, broken e.1 ≠ broken e.2) ∧
    broken 0 ≠ broken 11 := by
  decide +kernel

-- The items of the triangle: the ends of its edges between two dummies.
example : items [(0, 1), (1, 2), (0, 2)] = [0, 0, 1, 1, 2, 0, 2, 0] := by decide

-- The empty edge list gives a `2 × 2` grid with 44 vertices, and one edge gives a `4 × 4` grid.
example : (output (0, [], 3)).1 = 44 ∧ (output (0, [], 3)).2.1.length = 90 := by decide +kernel
example : (output (2, [(0, 1)], 3)).1 = 176 ∧ (output (2, [(0, 1)], 3)).2.1.length = 375 := by
  decide +kernel

-- One edge `(0, 1)`: rows 1 and 2 stand for its ends. The cell of row 1 and column 2 has the edge
-- that makes the colors different, and the cells on the diagonal have the edge that makes them
-- equal.
example : ends 4 1 (col 4 1 2) = true ∧ same (items [(0, 1)]) 1 (col 4 1 2) = false ∧
    ∀ i < 4, same (items [(0, 1)]) i (col 4 i i) = true := by
  decide +kernel

-- The output is a well-formed instance for every edge list, also for one with a loop.
example : WellFormed (output (1, [(0, 0)], 3)) := output_wellFormed _

-- 3-COLORABILITY on planar Hamiltonian graphs is NP-hard.
example : NPHard threeColorabilityPlanarHamiltonianDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_threeColorabilityPlanarHamiltonian

-- One polynomial-time map accepts the empty conjunction, rejects a single empty clause and rejects
-- a truncated length prefix.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    threeColorabilityPlanarHamiltonianDec (f (encodeCNF [])) = true ∧
    threeColorabilityPlanarHamiltonianDec (f (encodeCNF [[]])) = false ∧
    threeColorabilityPlanarHamiltonianDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_threeColorabilityPlanarHamiltonian
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf, satDec_encodeCNF, Bool.eq_false_iff]
  refine ⟨⟨fun _ => false, by simp⟩, fun h => ?_, satDec_of_decodeCNF_eq_none rfl⟩
  have := (satDec_encodeCNF [[]]).mp h
  simp [CNFSat] at this

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianHardness
