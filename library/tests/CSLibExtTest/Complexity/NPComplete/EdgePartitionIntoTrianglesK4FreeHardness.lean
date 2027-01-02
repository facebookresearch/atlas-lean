/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to EDGE PARTITION INTO TRIANGLES for K₄-free graphs: tests

The theorem and the NP-hardness it gives, some vertices of the graphs of two small formulas with
their neighbours, and the instances of a satisfiable, an unsatisfiable, an empty and some malformed
formulas.
-/

namespace CSLibExtTest.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeHardness

open MetaMathlibExt.Complexity.NPComplete EdgePartitionIntoTrianglesK4Free
open EdgePartitionIntoTriangles (EdgePartitionIntoTrianglesFeasible)
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec edgePartitionIntoTrianglesK4FreeDec :=
  satDec_polyManyOneRed_edgePartitionIntoTrianglesK4Free

example : NPHard edgePartitionIntoTrianglesK4FreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_edgePartitionIntoTrianglesK4Free

/-- The formula `x₀ ∨ x₀ ∨ x₀`. -/
private abbrev pos : List (ℕ × Bool) := [(0, true), (0, true), (0, true)]

/-- The formula `¬x₀ ∨ ¬x₀ ∨ ¬x₀`. -/
private abbrev neg : List (ℕ × Bool) := [(0, false), (0, false), (0, false)]

-- With one clause, the vertex `(3, 0, 0)` lies on the cycle of the position `0` and on the cube.
example : (cells 3).filter (fun c => edge (conflict [pos]) 3 (3, 0, 0) c) =
    [(5, 0, 0), (5, 1, 1), (6, 0, 1), (7, 0, 0)] := by
  decide +kernel

example : (cells 3).filter (fun a => edge (conflict [pos]) 3 a (3, 0, 0)) =
    [(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, 0, 0)] := by
  decide +kernel

-- The positions `0` and `3` of `[pos, neg]` conflict, so their cycles share the vertex `(2, 0, 3)`,
-- and `(2, 3, 0)` is not a vertex.
example : (cells 6).filter (fun c => edge (conflict [pos, neg]) 6 (2, 0, 3) c) =
    [(5, 0, 3), (6, 0, 3), (6, 3, 0)] := by
  decide +kernel

example : (cells 6).filter (fun a => edge (conflict [pos, neg]) 6 a (2, 0, 3)) =
    [(0, 0, 0), (1, 0, 0), (1, 3, 0)] := by
  decide +kernel

example : (cells 6).filter (fun c => edge (conflict [pos, neg]) 6 (2, 3, 0) c) = [] := by
  decide +kernel

-- The formula with the one clause `pos` is satisfiable, so its instance is a yes-instance.
example : WellFormed (toInstance (1, [pos])) ∧
    EdgePartitionIntoTrianglesFeasible (toInstance (1, [pos])) :=
  (toInstance_correct _).mp ⟨by simp [MonotoneThreeSat.WellFormed], [true], by simp⟩

-- The formula with the clauses `pos` and `neg` is not: its instance is well formed, and its graph
-- has no edge partition into triangles.
example : WellFormed (toInstance (1, [pos, neg])) ∧
    ¬EdgePartitionIntoTrianglesFeasible (toInstance (1, [pos, neg])) := by
  have h := target_correct (φ := [pos, neg]) (n := 1) (by simp [MonotoneThreeSat.WellFormed])
  have hw : wellFormed (1, [pos, neg]) = true := by decide
  simp only [toInstance, hw, ite_true]
  refine ⟨h.1, fun hf => ?_⟩
  obtain ⟨a, -, ha⟩ := h.2.mpr hf
  simp at ha

-- The empty formula gives a graph without edges.
example : toInstance (2, []) = (233, []) := by decide +kernel

-- A clause with two literals, with literals of both signs, or with a variable out of range gives
-- the malformed instance.
example : toInstance (1, [[(0, true), (0, true)]]) = (0, [(0, 0)]) := by decide
example : toInstance (1, [[(0, true), (0, false), (0, true)]]) = (0, [(0, 0)]) := by decide
example : toInstance (1, [[(1, true), (1, true), (1, true)]]) = (0, [(0, 0)]) := by decide

example : ¬WellFormed (0, [(0, 0)]) := by
  simp [WellFormed, EdgePartitionIntoTriangles.WellFormed]

end CSLibExtTest.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeHardness
