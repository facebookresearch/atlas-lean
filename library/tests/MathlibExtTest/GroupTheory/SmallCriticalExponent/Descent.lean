/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.Descent

open MathlibExt.LocalIncrement Set

-- A constant label lifts on every level, even with no nontrivial superlevels above one.
example {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] :
    ∃ d, LiftOn (fun _ : X => (1 : G)) d univ := by
  apply exists_lift_of_descent (F := fun _ => 1) continuous_const (fun _ => zero_lt_one)
    (fun _ _ => rfl) ⟨1, zero_le_one, fun _ => le_rfl⟩
  intro c hc d hd
  refine ⟨0, le_rfl, hc, ?_⟩
  by_cases h : c < 1
  · exact ⟨d, hd.mono (fun _ _ => h), fun _ _ => rfl⟩
  refine ⟨fun _ _ => 1, ⟨?_, ?_, ?_⟩, fun _ hx => (h hx).elim⟩
  · exact fun _ _ => ⟨fun _ => 1, Filter.Eventually.of_forall fun _ =>
      Filter.Eventually.of_forall fun _ => (mul_one _).symm⟩
  · simp
  · simp
