/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.HermiteCurvatureEnergy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checks for Hermite beam end forces and curvature energy

The tip-deflection case fixes the four force signs and the energy factor of one half.
A rigid rotation has zero curvature energy at every positive span and rigidity.
-/

open Mechanics.EulerBernoulli HermiteCubic Matrix intervalIntegral

private theorem unit_tip_deflection :
    beamEndForces 1 1 (hermite 1 0 0 1 0) = ![-12, -6, 12, -6] ∧
      (∫ x in (0 : ℝ)..1, (iteratedDeriv 2 (hermite 1 0 0 1 0) x) ^ 2) / 2 = 6 := by
  obtain ⟨hf, hu⟩ := hermite_end_forces_and_curvature_energy (EI := 1) (L := 1)
    (by norm_num) (by norm_num) ![0, 0, 1, 0]
  constructor
  · simp only [Fin.isValue, Matrix.cons_val] at hf
    rw [hf]
    funext i
    fin_cases i <;> norm_num [beamStiffness, mulVec, dotProduct, Fin.sum_univ_four]
  · rw [beamStiffness_quad_form] at hu
    norm_num at hu ⊢
    linarith

-- Dropping the factor of one half would give the wrong energy for the same field.
private theorem unit_tip_energy_ne_twice :
    (∫ x in (0 : ℝ)..1, (iteratedDeriv 2 (hermite 1 0 0 1 0) x) ^ 2) / 2 ≠ 12 := by
  rw [unit_tip_deflection.2]
  norm_num

-- Both end slopes contribute for the cubic y(x) = 2 − x + x² + x³ on a nonunit span.
private theorem mixed_end_data :
    beamEndForces 3 2 (hermite 2 2 (-1) 12 15) = ![18, -6, -18, 42] ∧
      (∫ x in (0 : ℝ)..2, 3 * (iteratedDeriv 2 (hermite 2 2 (-1) 12 15) x) ^ 2) / 2 = 228 := by
  obtain ⟨hf, hu⟩ := hermite_end_forces_and_curvature_energy (EI := 3) (L := 2)
    (by norm_num) (by norm_num) ![2, -1, 12, 15]
  constructor
  · simp only [Fin.isValue, Matrix.cons_val] at hf
    rw [hf]
    funext i
    fin_cases i <;> norm_num [beamStiffness, mulVec, dotProduct, Fin.sum_univ_four]
  · rw [beamStiffness_quad_form] at hu
    norm_num at hu ⊢
    linarith

private theorem rigid_linear_mode {EI L : ℝ} (hEI : 0 < EI) (hL : 0 < L) :
    beamEndForces EI L (hermite L 0 1 L 1) = 0 ∧
      (∫ x in (0 : ℝ)..L, EI * (iteratedDeriv 2 (hermite L 0 1 L 1) x) ^ 2) / 2 = 0 := by
  simpa [beamStiffness_mulVec_rotation] using
    hermite_end_forces_and_curvature_energy hEI hL ![0, 1, L, 1]
