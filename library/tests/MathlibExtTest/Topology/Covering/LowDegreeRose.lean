/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.LowDegreeRose
import Mathlib.Tactic

noncomputable section
open RoseCover Set Function
open GridComb (petal)

namespace RoseCoverTest

-- The names and positive orientations of the two petals are not interchangeable.
example (t : unitInterval) : (petal false t).val = ((t.val : UnitAddCircle), 0) ∧
    (petal true t).val = (0, (t.val : UnitAddCircle)) := ⟨petal_left t, petal_right t⟩

example : ¬ Over (projection (double 0)) (projection (double 1)) := by
  rw [double_iso_iff]; decide

-- The two petals have the same cycle types in these cyclic triple covers. A simultaneous
-- relabelling cannot turn (r,r) into (r,r⁻¹), even without a marked sheet.
example : ¬ Over (projection (triple 2)) (projection (triple 3)) := by
  rw [triple_iso_iff]; decide

private abbrev nonnormal := triple 4
private abbrev lab := labels nonnormal
private abbrev cov := covering nonnormal

-- Traverse a then b (in that order) from sheet zero in the two-transposition model.
example : cov.monodromy (.mk ((petal false).trans (petal true))) (lab 0) = lab 2 := by
  rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]
  exact (congrArg (cov.monodromy (.mk (petal true))) (edge_transport nonnormal false 0)).trans
    ((edge_transport nonnormal true _).trans (congrArg lab (by decide)))

example : cov.monodromy (.mk ((petal true).trans (petal false))) (lab 0) = lab 1 := by
  rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]
  exact (congrArg (cov.monodromy (.mk (petal false))) (edge_transport nonnormal true 0)).trans
    ((edge_transport nonnormal false _).trans (congrArg lab (by decide)))

example : edge nonnormal false 2 1 = vertex nonnormal 2 :=
  (edge nonnormal false 2).target.trans (congrArg (vertex nonnormal) (by decide))

-- Three marks on the same nonnormal model, no deck map to change the mark.
example : ¬ Marked (projection nonnormal) (projection nonnormal)
    (vertex nonnormal 0) (vertex nonnormal 1) := by
  exact fun H ↦ (by decide : (4 : Fin 13) ≠ 5) ((marked_triple_iff 4 5).mp H)

example : Nat.card (deck (projection nonnormal)) = 1 ∧
    ¬ (FundamentalGroup.mapOfEq (projection nonnormal)
      (projection_vertex nonnormal 0)).range.Normal := by
  constructor
  · exact (deck_triple 4).trans (by decide)
  · rw [triple_normal_iff]; decide

-- A nontrivial deck rotation of the cyclic cover changes the marked sheet and still commutes
-- with both positive steps, including when the second is the inverse of the first.
example : Marked (projection (triple 3)) (projection (triple 3))
    (vertex (triple 3) 0) (vertex (triple 3) 1) := by
  apply (based_iso_iff _ _ _).mpr
  exact ⟨finRotate 3, by decide, by decide⟩

-- Changing the labels preserves the parameter of every actual edge, not just its endpoints.
example (t : unitInterval) : relabel (triple 3) (b := triple 3) (finRotate 3) (by decide)
    (edgePoint (triple 3) true 0 t) = edgePoint (triple 3) true 1 t :=
  (relabel_edge (triple 3) (b := triple 3) (finRotate 3) (by decide) true 0 t).trans
    (congrArg (fun i ↦ edgePoint (triple 3) true i t) (by decide))

example : Over (projection (triple 0)) (CyclicWedgeCover.projection (0 : UnitAddCircle) 3) :=
  CyclicExample.triple_model

-- Degrees zero and one are not quietly counted by the low-degree enumeration. The general
-- construction also gives the correct empty fibre and the one-sheet identity steps.
example (x : CyclicWedgeCover.base (0 : UnitAddCircle)) :
    Nat.card ((projection (fun _ ↦ (1 : Equiv.Perm (Fin 0)))) ⁻¹' {x}) = 0 := fiber_count _ _

example (k : Bool) (i : Fin 1) : (covering (fun _ ↦ (1 : Equiv.Perm (Fin 1)))).monodromy
    (.mk (petal k)) (labels _ i) = labels _ i := edge_transport _ k i

end RoseCoverTest
