/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Incidence
public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Separation
public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Connected
public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Switches

/-! # A lattice instance for exact cover by triples -/
@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
open Board (gap unit_iff_gap)

variable {x : Input}

private theorem grid_plan (hm : 0 < rows x) : (grid x).Plan (fibres x) site where
  nonempty := fun c _ => nonempty_fibres x c
  connected := fun c _ => connected_fibres x c
  separate := separated x
  inputs := inputs_grid
  outputs := outputs_grid
  vacant := by
    intro h hh hs
    obtain ⟨c, hc, hsc⟩ := Finset.mem_biUnion.mp hs
    have hb := grid_correct hm
    obtain ⟨p, hp, e⟩ := inputs_grid h hh
    have he := separated _ _ (hb.parent_mem h hh) _ hc p hp _ hsc (unit_iff_gap.mp e).le
    have hpos := hb.three h hh
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < ((grid x).ports h).card by omega)
    obtain ⟨q, hq, eq⟩ := outputs_grid h hh d hd
    have he' := separated x d (Finset.mem_insert_of_mem (hb.subset h hh hd)) c hc q hq _ hsc
      (unit_iff_gap.mp eq).le
    have hlt := hb.lower h hh d hd
    rw [he, he'] at hlt
    exact lt_irrefl _ hlt

/-- The points of all enlarged regions of the switch board of `x`. -/
noncomputable def layout (x : Input) := (grid x).Pts ((grid x).enlarged (fibres x) site)

/-- If `0 < rows x`, the unit graph on `layout x` has `3 * budget x + 1` components. -/
theorem count_layout (hm : 0 < rows x) :
    Nat.card (unitGraph (layout x)).ConnectedComponent = 3 * budget x + 1 := by
  rw [layout, ((grid_plan hm).drawing (grid_correct hm) (grid_charge x)).componentCount
    (grid_correct hm), card_grid]

/-- A well-formed `x` with `0 < rows x` is feasible iff `≤ budget x` points connect `layout x`. -/
theorem layout_correct (wf : ExactCoverBy3Sets.WellFormed x) (hm : 0 < rows x) :
    ExactCoverBy3Sets.ExactCoverBy3SetsFeasible x ↔
      ∃ s : Finset Pt, s.card ≤ budget x ∧ (unitGraph (layout x ∪ s)).Connected := by
  rw [← routed_iff wf, ← grid_solved_iff hm]
  exact ((grid_plan hm).drawing (grid_correct hm) (grid_charge x)).solved_iff
    (grid_correct hm) (card_grid x)

/-- If `0 < rows x`, then `layout x` is made of pluses at scaled points and crosses at junctions. -/
theorem layout_eq (hm : 0 < rows x) : layout x =
    (((grid x).Pts (fibres x)).biUnion fun p => Board.plus (Board.trip p)) ∪
    (grid x).holes.biUnion fun h => Board.cross (Board.trip (site h)) :=
  (grid_plan hm).enlarged_pts (grid_correct hm)

/-- For well-formed `x` with rows, `layout x` at the least possible bound is feasible iff `x` is. -/
theorem feasible_layout (wf : ExactCoverBy3Sets.WellFormed x) (hm : 0 < rows x)
    {i : GeometricSteinerTreeInstance} (hp : points i = layout x)
    (hb : i.2 + 1 = (points i).card + budget x) :
    ExactCoverBy3Sets.ExactCoverBy3SetsFeasible x ↔ GeometricSteinerTreeFeasible i := by
  rw [feasible_iff_exists_connect (by rw [hp]; exact count_layout hm) hb, hp]
  exact layout_correct wf hm

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
