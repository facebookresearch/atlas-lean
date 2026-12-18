/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ConstrainedTriangulationInstance) :
    constrainedTriangulationDec (bitEncode i) = true ↔
      WellFormed i ∧ ConstrainedTriangulationFeasible i := by
  simp [constrainedTriangulationDec, bitDecode_bitEncode]

/-- The points `(0, 0)` and `(1, 0)`, each coordinate `p - q` written as `(p, q)`. -/
private abbrev pts : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 0)), ((1, 0), (0, 0))]

/-- `coord` reads `p - q` per coordinate, and `(0, 0)` for a missing vertex. -/
example : coord (2, [], pts) 1 = (1, 0) ∧ coord (2, [], [((0, 3), (5, 2))]) 0 = (-3, 3) ∧
    coord (2, [], [((0, 3), (5, 2))]) 1 = (0, 0) := by
  decide

/-- On two vertices any two edges are the same edge, so the segment condition holds
vacuously for the complete graph. -/
private theorem top_segments (E : List (ℕ × ℕ)) (C : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    SegmentsMeetAtEndpoints (2, E, C) ⊤ := by
  intro v w x y h₁ h₂ hne
  exfalso
  apply hne
  fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y <;>
    simp_all [Sym2.eq_swap]

/-- The graph of the single edge `0 — 1` is complete. -/
private theorem edge_graph (C : List ((ℕ × ℕ) × (ℕ × ℕ))) : Graph (2, [(0, 1)], C) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- With the edge given, the segment between the two points triangulates them. -/
private theorem edge_feasible (C : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    ConstrainedTriangulationFeasible (2, [(0, 1)], C) :=
  ⟨⊤, (edge_graph C).ge, top_segments _ _, fun _ _ _ => le_top⟩

/-- The decision problem accepts the two points with the edge between them. -/
example : constrainedTriangulationDec
    (bitEncode ((2, [(0, 1)], pts) : ConstrainedTriangulationInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], pts) : ConstrainedTriangulationInstance) :=
    ⟨by decide, rfl, by decide⟩
  simp [constrainedTriangulationDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Without the edge no triangulation exists: the empty graph is not maximal, since the
segment between the two points can be added. -/
private theorem no_edge_infeasible : ¬ ConstrainedTriangulationFeasible (2, [], pts) := by
  rintro ⟨T, hT, -, hmax⟩
  have := hmax (top_segments _ _) le_top
  have h01 := hT (this (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by simp))
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h01

/-- It rejects the two well-formed points without an edge. -/
example : WellFormed ((2, [], pts) : ConstrainedTriangulationInstance) ∧
    constrainedTriangulationDec (bitEncode ((2, [], pts) : ConstrainedTriangulationInstance)) =
      false :=
  ⟨⟨by decide, rfl, by decide⟩, by
    simp [constrainedTriangulationDec, bitDecode_bitEncode, no_edge_infeasible]⟩

/-- Malformed but feasible: both vertices at the origin; the one edge still meets the segment
condition, and the decision problem rejects the instance only through `WellFormed`. -/
example :
    ConstrainedTriangulationFeasible (2, [(0, 1)], [((0, 0), (0, 0)), ((0, 0), (0, 0))]) ∧
    constrainedTriangulationDec
      (bitEncode ((2, [(0, 1)], [((0, 0), (0, 0)), ((0, 0), (0, 0))]) :
        ConstrainedTriangulationInstance)) = false := by
  have hw : ¬ WellFormed
      ((2, [(0, 1)], [((0, 0), (0, 0)), ((0, 0), (0, 0))]) : ConstrainedTriangulationInstance) :=
    fun h => absurd (h.2.2 (a₁ := 0) (a₂ := 1) rfl) (by decide)
  exact ⟨edge_feasible _, by simp [constrainedTriangulationDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a missing coordinate pair. -/
example :
    ¬ WellFormed ((2, [(0, 1)], [((0, 0), (0, 0))]) : ConstrainedTriangulationInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : constrainedTriangulationDec [true] = false := by
  have h : bitDecode (α := ConstrainedTriangulationInstance) [true] = none := rfl
  simp [constrainedTriangulationDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
