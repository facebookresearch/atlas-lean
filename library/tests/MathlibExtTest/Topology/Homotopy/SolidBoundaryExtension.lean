/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SolidBoundaryExtension
import Mathlib.Tactic

noncomputable section
open Set Metric Topology Function ContinuousMap SolidBoundary
local notation "T" => UnitAddCircle
local notation "B" => T × T
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => T × D

-- The identity seam fills in the solid target, but cannot fill with image on the rim.
example : Nonempty (Extensions rim) ∧ IsEmpty (Extensions (ContinuousMap.id B)) := by
  refine ⟨⟨⟨ContinuousMap.id V, rfl⟩⟩, ⟨fun F ↦ ?_⟩⟩
  have h := ((torus_iff (ContinuousMap.id B) 0).mp ⟨F⟩).2
  exact one_ne_zero ((meridian_snd 0).symm.trans h)

-- Interchanging longitude and meridian fails even for maps into the SOLID target.
example : IsEmpty (Extensions (rim.comp (Homeomorph.prodComm T T).toContinuousMap)) := by
  refine ⟨fun F ↦ ?_⟩
  let b := rim.comp (Homeomorph.prodComm T T).toContinuousMap
  have h := (solid_iff b 0).mp ⟨F⟩
  have eq : ContinuousMap.fst.comp b = ContinuousMap.snd :=
    ContinuousMap.ext fun z ↦ (rim_apply z.2 z.1).1
  rw [eq, meridian_snd] at h; exact one_ne_zero h

end
