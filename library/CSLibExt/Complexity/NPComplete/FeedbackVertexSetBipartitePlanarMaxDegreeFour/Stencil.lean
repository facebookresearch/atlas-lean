/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Directions

/-!
# A finite test for the edges of one cell

Assign each incidence to its variable's cell, so the far endpoint of a seam incidence may
be on any of the four boundaries. Include all actual center positions as singleton segments.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open Grid

/-- The position of a variable or a clause relative to its owning cell. -/
@[expose] public def center : Var ⊕ Row → Point := Sum.elim variablePoint clausePoint

/-- Coordinates of a potential incidence relative to the cell containing the variable. -/
@[expose] public def line (c : Row) (j : Fin 3) : Point × Point :=
  (variablePoint (target c j).2, tip c j)

/-- All potential incidences and all center positions, the latter as singleton segments. -/
@[expose] public def stencil : List (Point × Point) :=
  ((List.finRange 44).flatMap fun c =>
    ((List.finRange 3).filter fun j => j ≤ last true true c).map (line c)) ++
  ((List.finRange 15).map fun x => (variablePoint x, variablePoint x)) ++
  ((List.finRange 44).map fun c => (clausePoint c, clausePoint c))

/-- Every potential incidence appears in the stencil. -/
public theorem line_mem (c : Row) (j : Fin 3) (h : j ≤ last true true c) : line c j ∈ stencil := by
  apply List.mem_append_left
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨c, List.mem_finRange _, ?_⟩
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true h⟩)

/-- Every center appears as a singleton in the stencil. -/
public theorem center_mem (x : Var ⊕ Row) : (center x, center x) ∈ stencil := by
  cases x with
  | inl v =>
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_finRange v)
  | inr c =>
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_finRange c)

/-- Distinct local vertices have distinct coordinates. -/
public theorem center_inj : Function.Injective center := by
  have h : ∀ i j, center i = center j → i = j := by decide +kernel
  exact fun _ _ => h _ _

/-- All actual centers lie in a rectangle narrower and shorter than one pitch. -/
public theorem center_bounds : ∀ x, -54 ≤ (center x).1 ∧ (center x).1 ≤ 972 ∧
    -108 ≤ (center x).2 ∧ (center x).2 ≤ 864 := by
  decide +kernel

/-- Endpoints of each local segment lie in the closed box, and the first is in its
interior unless the segment is a singleton. -/
public theorem bounds : ∀ e ∈ stencil,
    (-108 ≤ e.1.1 ∧ e.1.1 ≤ 972 ∧ -108 ≤ e.1.2 ∧ e.1.2 ≤ 972) ∧
    (-108 ≤ e.2.1 ∧ e.2.1 ≤ 972 ∧ -108 ≤ e.2.2 ∧ e.2.2 ≤ 972) ∧
    (e.1 = e.2 ∨ (-108 < e.1.1 ∧ e.1.1 < 972 ∧ -108 < e.1.2 ∧ e.1.2 < 972)) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
-- The fixed stencil gives more than 25,000 segment pairs, including singleton tests.
private theorem check : ∀ e ∈ stencil, ∀ f ∈ stencil,
    e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 → separated e.1 e.2 f.1 f.2 := by
  decide +kernel

/-- Any two entries of the stencil with no shared endpoint give disjoint closed segments. -/
public theorem local_disjoint {e f : Point × Point} (he : e ∈ stencil) (hf : f ∈ stencil)
    (h₁ : e.1 ≠ f.1) (h₂ : e.1 ≠ f.2) (h₃ : e.2 ≠ f.1) (h₄ : e.2 ≠ f.2) :
    Disjoint (segment ℝ (plane e.1) (plane e.2)) (segment ℝ (plane f.1) (plane f.2)) :=
  separated_disjoint (check _ he _ hf h₁ h₂ h₃ h₄)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
