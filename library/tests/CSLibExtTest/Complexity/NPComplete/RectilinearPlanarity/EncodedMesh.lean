/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.EncodedMesh

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : (gateBoard []).w = 10 ∧ (gateBoard []).h = 6 := ⟨rfl,rfl⟩

example : RectilinearPlanarityFeasible (gateGraph []) :=
  ((gateGraph_iff []).mpr ⟨fun _ => false, by simp⟩).2

example : ¬ (WellFormed (gateGraph [((8,true),(8,true),(8,true),(8,true))]) ∧
    RectilinearPlanarityFeasible (gateGraph [((8,true),(8,true),(8,true),(8,true))])) := by
  rw [gateGraph_iff]
  rintro ⟨a,ha⟩
  cases h : a 8 <;> simp [Gate.holds,signal,ThreeDimensionalIsingSpinGlass.spin,h] at ha

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
