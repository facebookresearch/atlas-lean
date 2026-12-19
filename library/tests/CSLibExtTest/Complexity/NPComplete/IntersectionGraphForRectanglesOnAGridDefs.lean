/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGridDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid

open MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid
  (IntersectionGraphForSegmentsOnAGridInstance Graph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- An edge on a `1 × 2` grid. -/
private abbrev edge : IntersectionGraphForSegmentsOnAGridInstance := (2, [(0, 1)], 1, 2)

/-- Two isolated vertices on a `1 × 1` grid. -/
private abbrev pair : IntersectionGraphForSegmentsOnAGridInstance := (2, [], 1, 1)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntersectionGraphForSegmentsOnAGridInstance) :
    intersectionGraphForRectanglesOnAGridDec (bitEncode i) = true ↔
      IntersectionGraphForSegmentsOnAGrid.WellFormed i ∧
        IntersectionGraphForRectanglesOnAGridFeasible i := by
  simp [intersectionGraphForRectanglesOnAGridDec, bitDecode_bitEncode]

/-- `RectOnGrid` admits a one-point rectangle and rejects one that leaves the grid. -/
example : RectOnGrid 1 1 ((1, 1), (1, 1)) ∧ ¬ RectOnGrid 1 1 ((1, 1), (2, 1)) := by
  unfold RectOnGrid; decide

/-- Closed rectangles that share only a corner intersect. -/
example : (rectPoints ((1, 1), (1, 1)) ∩ rectPoints ((1, 1), (2, 2))).Nonempty :=
  ⟨(1, 1), by simp [rectPoints], by simp [rectPoints, Prod.mk_le_mk]⟩

/-- The point `(1, 1)` and the rectangle from `(1, 1)` to `(1, 2)` meet at `(1, 1)`. -/
private theorem edge_feasible : IntersectionGraphForRectanglesOnAGridFeasible edge := by
  let f : Fin 2 → (ℕ × ℕ) × (ℕ × ℕ) := fun v =>
    if v = 0 then ((1, 1), (1, 1)) else ((1, 1), (1, 2))
  have meet : (rectPoints ((1, 1), (1, 1)) ∩ rectPoints ((1, 1), (1, 2))).Nonempty :=
    ⟨(1, 1), by simp [rectPoints], by simp [rectPoints, Prod.mk_le_mk]⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f]
  · intro v
    fin_cases v <;> (unfold RectOnGrid; decide)
  · intro u v huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact iff_of_true (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) (by simpa [f] using meet)
    · exact iff_of_true (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
        (by simpa [f, Set.inter_comm] using meet)
    · exact absurd rfl huv

/-- The decision problem accepts the edge on the `1 × 2` grid. -/
example : intersectionGraphForRectanglesOnAGridDec (bitEncode edge) = true := by
  have hw : IntersectionGraphForSegmentsOnAGrid.WellFormed edge := by
    unfold IntersectionGraphForSegmentsOnAGrid.WellFormed; decide
  simp [intersectionGraphForRectanglesOnAGridDec, bitDecode_bitEncode, hw, edge_feasible]

/-- The `1 × 1` grid holds one rectangle only, so two vertices cannot get distinct rectangles. -/
private theorem pair_infeasible : ¬ IntersectionGraphForRectanglesOnAGridFeasible pair := by
  rintro ⟨f, hf, hgrid, -⟩
  have g0 : RectOnGrid 1 1 (f 0) := hgrid 0
  have g1 : RectOnGrid 1 1 (f 1) := hgrid 1
  unfold RectOnGrid at g0 g1
  have h : f 0 = f 1 := by
    simp only [Prod.ext_iff]
    omega
  exact absurd (hf h) (by decide)

/-- The decision problem rejects the well-formed pair on the `1 × 1` grid. -/
example : IntersectionGraphForSegmentsOnAGrid.WellFormed pair ∧
    intersectionGraphForRectanglesOnAGridDec (bitEncode pair) = false := by
  refine ⟨by unfold IntersectionGraphForSegmentsOnAGrid.WellFormed; decide, ?_⟩
  simp [intersectionGraphForRectanglesOnAGridDec, bitDecode_bitEncode, pair_infeasible]

/-- The empty graph on a grid of width `0` is feasible: there is nothing to place. -/
private theorem empty_feasible : IntersectionGraphForRectanglesOnAGridFeasible
    ((0, [], 0, 1) : IntersectionGraphForSegmentsOnAGridInstance) :=
  ⟨Fin.elim0, fun a => a.elim0, fun v => v.elim0, fun u => u.elim0⟩

/-- Well-formedness requires a positive grid width, so the decision problem rejects it. -/
example : ¬ IntersectionGraphForSegmentsOnAGrid.WellFormed
      ((0, [], 0, 1) : IntersectionGraphForSegmentsOnAGridInstance) ∧
    intersectionGraphForRectanglesOnAGridDec
      (bitEncode ((0, [], 0, 1) : IntersectionGraphForSegmentsOnAGridInstance)) = false := by
  have hw : ¬ IntersectionGraphForSegmentsOnAGrid.WellFormed
      ((0, [], 0, 1) : IntersectionGraphForSegmentsOnAGridInstance) := by
    unfold IntersectionGraphForSegmentsOnAGrid.WellFormed; decide
  exact ⟨hw, by simp [intersectionGraphForRectanglesOnAGridDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : intersectionGraphForRectanglesOnAGridDec [true] = false := by
  have h : bitDecode (α := IntersectionGraphForSegmentsOnAGridInstance) [true] = none := rfl
  simp [intersectionGraphForRectanglesOnAGridDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid
