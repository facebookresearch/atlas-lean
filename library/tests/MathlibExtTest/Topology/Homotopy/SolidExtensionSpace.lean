/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SolidExtensionSpace
import Mathlib.Tactic

noncomputable section
open Set Metric Topology Function ContinuousMap SolidBoundary
local notation "T" => UnitAddCircle
local notation "B" => T × T
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => T × D

-- Existence and contractibility coincide, but only for the correct target-specific test.
example (b : C(B, V)) (u : T) : ContractibleSpace (Extensions b) ↔
    meridian (ContinuousMap.fst.comp b) u = 0 := by
  rw [← solid_iff b u]; constructor
  · intro _; exact ⟨(id_nullhomotopic (Extensions b)).choose⟩
  · rintro ⟨F⟩; exact (contractible_iff_id_nullhomotopic _).mpr ⟨F, (solid_contracts F).homotopic⟩

-- The zero phase corresponds to the chosen center, rather than some unspecified extension.
example (b : C(B, T)) (G : Extensions b) :
    ∃ e : {l : C(V, ℝ) // ∀ z : B, l (rim z) = 0} ≃ₜ Extensions b,
      e ⟨0, fun _ ↦ rfl⟩ = G := by
  obtain ⟨e, h⟩ := phase_coordinates G
  refine ⟨e, Subtype.ext (ContinuousMap.ext fun z ↦ ?_)⟩
  exact (h ⟨0, fun _ ↦ rfl⟩ z).trans (add_zero _)

end
