/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AffineRoadAugmentation

namespace MathlibExtTest.GameTheory.AffineRoadAugmentation

open MathlibExt.GameTheory.SelfishRouting RoutingInstance Function

-- Add a second road in parallel. The old road costs 3, the new one costs 1 at every load.
private def before : RoutingInstance Unit Unit Unit where
  commodity _ := ()
  edges _ := {()}
  latency _ _ := 3

private def after : RoutingInstance Bool Unit Bool where
  commodity _ := ()
  edges p := {p}
  latency e _ := if e then 1 else 3

private def roads : before.RoadAugmentation after where
  edge := ⟨fun _ => false, fun _ _ _ => Subsingleton.elim ..⟩
  path := ⟨fun _ => false, fun _ _ _ => Subsingleton.elim ..⟩
  commodity_path _ := rfl
  edges_path _ := by simp [before, after]
  latency_edge _ := rfl

-- An arbitrary old load is preserved on the old road and vanishes on the new road.
example (f : Unit → ℝ) :
    after.edgeFlow (extend roads.path f 0) false = f () ∧
    after.edgeFlow (extend roads.path f 0) true = 0 := by
  rw [roads.edgeFlow_extend]
  constructor
  · change extend roads.edge (before.edgeFlow f) 0 (roads.edge ()) = _
    simp [roads.edge.injective.extend_apply, edgeFlow, before]
  · exact extend_apply' _ _ _ (by simp [roads])

-- The old unit flow remains feasible, but all equilibrium traffic can now use the new path.
private theorem feasible_before : before.IsFeasible (fun _ => 1) (fun _ => 1) := by
  simp [IsFeasible, before]

example : after.IsFeasible (fun _ => 1) (extend roads.path (fun _ => 1) 0) ∧
    after.cost (extend roads.path (fun _ => 1) 0) = 3 := by
  refine ⟨roads.isFeasible_extend feasible_before, ?_⟩
  rw [roads.cost_extend]
  norm_num [cost, edgeFlow, before]

private def useNew (q : Bool) : ℝ := if q then 1 else 0

example : after.cost useNew ≤ 4 / 3 * before.cost (fun _ => 1) := by
  apply roads.cost_le_four_thirds_of_affine (r := fun _ => 1) (a := fun _ => 0)
    (b := fun e => if e then 1 else 3) (fun _ => le_rfl) (fun e => by cases e <;> norm_num)
    (by simp [after]) feasible_before
  · constructor
    · intro q; cases q <;> norm_num [useNew]
    · intro i; cases i; simp [after, useNew]
  · intro p q _ hp
    cases p <;> cases q <;> norm_num [useNew, pathLatency, after] at *

end MathlibExtTest.GameTheory.AffineRoadAugmentation
