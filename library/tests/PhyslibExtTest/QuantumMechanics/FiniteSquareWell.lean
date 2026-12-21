/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumMechanics.FiniteSquareWell.Energy
import PhyslibExt.QuantumMechanics.FiniteSquareWell.Phase
import PhyslibExt.QuantumMechanics.FiniteSquareWell.Spectrum
import PhyslibExt.QuantumMechanics.FiniteSquareWell
import PhyslibExt.QuantumMechanics.FiniteSquareWell.Transfer
import Mathlib.Tactic.Linter

/-!
# Checks for finite square well matching

## i. Thresholds and the exterior

The first odd level is not bound exactly at its threshold. A constant tail at zero
energy also cannot define a square-integrable state.
-/

open FiniteSquareWell Real MeasureTheory

example : ¬ levelPhase 1 (π / 2) < π / 2 := by
  rw [levelPhase_lt_depth_iff 1 (by positivity)]
  rw [show 2 * (π / 2) / π = 1 by field_simp]
  norm_num

example {q : ℝ} (hq : π / 2 < q) : levelPhase 1 q < q := by
  rw [levelPhase_lt_depth_iff 1 (by linarith [pi_pos]), Nat.lt_ceil, lt_div_iff₀ pi_pos]
  norm_num
  linarith

example {u : ℝ → ℂ} (h : MemLp u 2 volume) (c : ℂ) (hc : ∀ x ≥ (0 : ℝ), u x = c) : c = 0 := by
  exact (affine_tail_vanishes (B := 0) h (by simpa using hc)).1

open WantedExt.Physics

example {a V : ℝ} (ha : 0 < a) :
    finiteSquareWellPotential a V (-a) = 0 ∧ finiteSquareWellPotential a V 0 = -V ∧
      finiteSquareWellPotential a V a = 0 := by
  simp [finiteSquareWellPotential, abs_of_nonneg ha.le, ha]

-- At the first odd threshold the well still has just one bound energy.
example : (finiteSquareWellEnergies 1 1 (π / 2) (1 / 2)).ncard = 1 := by
  have h := (finite_square_well_bound_states (m := 1) (ħ := 1) (a := π / 2) (V₀ := 1 / 2)
    (by norm_num) (by norm_num) (by positivity) (by norm_num)).2.2.2.1.2.1
  rw [h]
  norm_num [finiteSquareWellDepthPhase]
  rw [show 2 * (π / 2) / π = 1 by field_simp]
  norm_num

-- Doubling that width gives two bound energies, not three: the upper threshold stays excluded.
example : (finiteSquareWellEnergies 1 1 π (1 / 2)).ncard = 2 := by
  have h := (finite_square_well_bound_states (m := 1) (ħ := 1) (a := π) (V₀ := 1 / 2)
    (by norm_num) (by norm_num) pi_pos (by norm_num)).2.2.2.1.2.1
  rw [h]
  norm_num [finiteSquareWellDepthPhase, pi_ne_zero]

#print axioms WantedExt.Physics.finite_square_well_bound_states
#print axioms FiniteSquareWell.phase_is_level_iff
#print axioms FiniteSquareWell.tendsto_levelPhase
#print axioms FiniteSquareWell.oscillatory_tail_vanishes
#print axioms FiniteSquareWell.exponential_tail_decays

#lint only unusedArguments in PhyslibExt.QuantumMechanics.FiniteSquareWell.Phase
#lint only unusedArguments in PhyslibExt.QuantumMechanics.FiniteSquareWell.Transfer
#lint only unusedArguments in PhyslibExt.QuantumMechanics.FiniteSquareWell.Basic
#lint only unusedArguments in PhyslibExt.QuantumMechanics.FiniteSquareWell.Energy
#lint only unusedArguments in PhyslibExt.QuantumMechanics.FiniteSquareWell.Spectrum
#lint only unusedArguments in PhyslibExt.QuantumMechanics.FiniteSquareWell
