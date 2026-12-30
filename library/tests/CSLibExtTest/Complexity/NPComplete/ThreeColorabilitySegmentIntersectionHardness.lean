/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests of the segment intersection three-colorability reduction
-/

open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection
open MetaMathlibExt.Complexity.NPComplete.SegmentIntersectionClique (segPoints)
open Cslib.CookLevin

/-- Coincident vertical wires and a point on them become three distinct genuine segments. -/
example : WellFormed (separate [((1, 0), (1, 2)), ((1, 0), (1, 2)), ((1, 1), (1, 1))]) := by
  apply wellFormed
  simp [Straight, Prod.le_def]

/-- A contact at the common endpoint of perpendicular segments survives. -/
example : (segPoints (extend 3 0 ((0, 0), (1, 0))) ∩
    segPoints (extend 3 1 ((1, 0), (1, 1)))).Nonempty := by
  rw [meets (by decide) (by decide) (by simp [Straight, Prod.le_def])
    (by simp [Straight, Prod.le_def])]
  exact ⟨(1, 0), by decide⟩

/-- Even the largest extension cannot bridge a gap of one. -/
example : ¬ (segPoints (extend 3 1 ((0, 0), (1, 0))) ∩
    segPoints (extend 3 0 ((2, 0), (2, 1)))).Nonempty := by
  rw [meets (by decide) (by decide) (by simp [Straight, Prod.le_def])
    (by simp [Straight, Prod.le_def]), Set.Icc_inter_Icc, Set.nonempty_Icc]
  decide

/-- The same reduction accepts the empty formula and rejects an undecodable string. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    threeColorabilitySegmentIntersectionDec (f (encodeCNF [])) = true ∧
    threeColorabilitySegmentIntersectionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeColorabilitySegmentIntersection
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h]
  exact ⟨(Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).2
    ⟨fun _ => false, fun _ hc => by simp at hc⟩,
    Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl⟩
