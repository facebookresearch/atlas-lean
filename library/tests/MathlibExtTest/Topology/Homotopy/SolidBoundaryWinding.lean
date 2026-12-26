/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SolidBoundaryWinding
import Mathlib.Tactic

noncomputable section
open Set Metric Topology Function ContinuousMap SolidBoundary
local notation "T" => UnitAddCircle
local notation "B" => T × T
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => T × D

-- A single positive winding, measured at any longitude, obstructs a strict extension.
example (f : C(B, T)) (u v : T) (h : meridian f u = 1) :
    meridian f v = 1 ∧ ¬ ∃ F : C(V, T), F.comp rim = f := by
  have hv := (meridian_eq f v u).trans h
  exact ⟨hv, fun e ↦ one_ne_zero (hv.symm.trans ((circle_iff f v).mp e))⟩

-- Omitting a boundary point is impossible even after changing boundary parameters.
example (e : B ≃ₜ B) : range (rim.comp e.toContinuousMap) = {z : V | ‖(z.2 : ℂ)‖ = 1} := by
  rw [← rim_range]; exact e.surjective.range_comp rim

end
