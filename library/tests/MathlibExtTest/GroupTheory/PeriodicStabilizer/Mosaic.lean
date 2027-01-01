/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Mosaic

/-! Glue two identity bigons at turns whose initial factors need not be trivial. -/

open MathlibExt.GroupTheory.PeriodicStabilizer MulOpposite

example {G C : Type} [Group G] [MulAction Gᵐᵒᵖ C]
    (R : Bool → G → List G → Prop) (h : R true 1 [1]) (x z : G) :
    Mosaic R (fun _ (_ : C) => ()) true (x * z⁻¹) [1, z * x⁻¹, 1] := by
  refine Mosaic.glue (l := [1]) (k := [1]) rfl (by simp) (fun _ => rfl) (fun _ => rfl)
    (.tile ?_) (.tile ?_) <;> simpa
