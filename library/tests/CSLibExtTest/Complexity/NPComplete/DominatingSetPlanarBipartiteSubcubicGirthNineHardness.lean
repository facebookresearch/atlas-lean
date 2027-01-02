/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNineHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to DOMINATING SET on planar bipartite subcubic graphs of girth at least 9

The map replaces every vertex of a partial-grid instance by a path on seven vertices and every
edge by an edge between the ends of two paths.
-/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNineHardness

open MetaMathlibExt.Complexity.NPComplete DominatingSetPlanarBipartiteSubcubicGirthNine
open DominatingSetPartialGrid.Gadgets DominatingSetPartialGrid.Construction
open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin

-- A single vertex becomes a path on seven vertices, and the bound `1` becomes `3`.
example : stretch (fun _ => 0) (1, [], 1) =
    (7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], 3) := by decide

-- An edge becomes an edge from the end of the path of the vertex with the smaller label to the
-- start of the other path, whichever endpoint is listed first.
example : (stretch (fun v => v) (2, [(0, 1)], 1)).2.1.getLast? = some (6, 7) := by decide

example : (stretch (fun v => v) (2, [(1, 0)], 1)).2.1.getLast? = some (6, 7) := by decide

example : (stretch (fun v => 1 - v) (2, [(0, 1)], 1)).2.1.getLast? = some (13, 0) := by decide

-- The positive output of a variable gadget lies one step below the entry of its tile.
example : rank 1 (tileBase 1 0 0 + tInV) = rank 1 (varBase 0 + vPosOut) + 1 := by decide

-- The partial-grid instance of the empty formula is mapped to a yes-instance of the class.
example : WellFormed (stretch (rank 0) (grid [])) ∧
    DominatingSet.DominatingSetFeasible (stretch (rank 0) (grid [])) :=
  ⟨wellFormed_of_placed (placed_grid []) (grid_bounds []).1 (grid_bounds []).2.1,
    feasible_stretch_of_feasible (placed_grid [])
      ((feasible_grid []).2 ⟨[], fun _ hc => absurd hc List.not_mem_nil⟩)⟩

-- The formula `x₀` is mapped to a yes-instance, and the formula `x₀ ∧ ¬x₀` and the empty bit
-- string, which encodes no formula, are mapped to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    dominatingSetPlanarBipartiteSubcubicGirthNineDec (f (encodeCNF [[(0, true)]])) = true ∧
    dominatingSetPlanarBipartiteSubcubicGirthNineDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    dominatingSetPlanarBipartiteSubcubicGirthNineDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_dominatingSetPlanarBipartiteSubcubicGirthNine
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  exact ⟨⟨fun _ => true, by simp⟩, by simp [CNFSat], satDec_of_decodeCNF_eq_none rfl⟩

example : NPHard dominatingSetPlanarBipartiteSubcubicGirthNineDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_dominatingSetPlanarBipartiteSubcubicGirthNine

end CSLibExtTest.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNineHardness
