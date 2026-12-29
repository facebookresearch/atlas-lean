/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.Process.TwoRegimeDryingEquilibriumFloor
import Mathlib.Tactic.NormNum

/-! # Tests for the two-regime drying equilibrium floor -/

open Engineering.Process.Drying WantedExt.Physics

-- Both formulas include the switch time: with flux 4, area 3 and mass 6 it is 3.
example (t : ℝ) (ht : 0 ≤ t) :
    (t ≤ 3 → moistureTrajectory 1 4 10 2 1 t = 10 - 2 * t) ∧
    (3 ≤ t → moistureTrajectory 1 4 10 2 1 t = 1 + 3 * Real.exp (-(t - 3))) := by
  obtain ⟨_, _, hs, _⟩ := twoRegime_drying_equilibriumFloor
    (Xeq := 1) (Xc := 4) (X0 := 10) (ms := 6) (A := 3) (Nc := 4) (kd := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, hleft, _, hright, _, _, _⟩ := hs (by norm_num) (by norm_num)
  norm_num at hleft hright
  constructor
  · simpa using hleft t ht
  · simpa using hright t

-- Coincident equilibrium, critical and initial moisture: the entire trajectory is flat.
example (t : ℝ) (ht : 0 ≤ t) : moistureTrajectory 2 2 2 3 1 t = 2 ∧
    HasDerivAt (moistureTrajectory 2 2 2 3 1) 0 t := by
  obtain ⟨_, _, _, hn⟩ := twoRegime_drying_equilibriumFloor
    (Xeq := 2) (Xc := 2) (X0 := 2) (ms := 1) (A := 3) (Nc := 1) (kd := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hd, _, hflat⟩ := hn le_rfl
  have hval : moistureTrajectory 2 2 2 3 1 t = 2 := by simpa using hflat rfl t ht
  exact ⟨hval, by simpa [hval] using hd t ht⟩

-- Continuity still holds at the switch when the critical moisture is below equilibrium.
example : ContinuousAt (moistureTrajectory 2 1 3 2 1) 1 := by
  have h := twoRegime_drying_equilibriumFloor
    (Xeq := 2) (Xc := 1) (X0 := 3) (ms := 1) (A := 2) (Nc := 1) (kd := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h.2.1.continuousAt (x := 1)
