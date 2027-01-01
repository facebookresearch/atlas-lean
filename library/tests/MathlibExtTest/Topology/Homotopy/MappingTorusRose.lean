/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.MappingTorusRose
import Mathlib.Tactic

noncomputable section
open MappingTorusPresentation FundamentalGroup Set Function
open scoped unitInterval
open MappingTorusPresentation.RoseFiber
local notation "R" => CyclicWedgeCover.base (0 : UnitAddCircle)

example (i : Bool) : GridComb.positive i ≠ 1 := by
  obtain ⟨κ, mark, _⟩ := rose (.id R) rfl
  intro e; have h := mark i; rw [e, map_one] at h
  have z := congrArg (FreeGroup.lift (fun _ : Bool ↦ Multiplicative.ofAdd (1 : ℤ))) h
  rw [map_one, FreeGroup.lift_apply_of] at z
  exact (zero_ne_one : (0 : ℤ) ≠ 1) z

end
