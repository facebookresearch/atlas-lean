/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.Lift

open MathlibExt.LocalIncrement Set

example (G : Type*) [Group G] : ∃ a : G → G, ∀ g x, a (g * x) = g * a x :=
  exists_orbit_label fun _ _ _ h => mul_right_cancel h

example {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] (a : X → G) :
    LiftOn a (fun _ _ => 1) ∅ := by
  constructor <;> simp [LocalOn]
