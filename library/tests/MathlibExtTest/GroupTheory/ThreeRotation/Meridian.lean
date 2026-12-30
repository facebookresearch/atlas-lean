/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeRotation.Meridian

open ThreeRotation

local notation "Axis" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 : Type)
local notation "Longitude" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 : Type)

example (u : Longitude) : turn u (-north) = -north := by rw [turn_neg, turn_north]

example : ¬ (ContinuousMap.id Axis).Homotopic (⟨fun x => -x, continuous_neg⟩ : C(Axis, Axis)) :=
  incompatible_poles (fun _ _ => rfl) (fun u x => (turn_neg u x).symm)
    rfl rfl rfl (neg_neg _)

-- A quarter-turn takes the second basis vector to the third.
example (u : Longitude) (hu : u.val 0 = 0) (hv : u.val 1 = 1) :
    turnVec u !₂[0, 1, 0] = !₂[0, 0, 1] := by simp [turnVec, hu, hv]
