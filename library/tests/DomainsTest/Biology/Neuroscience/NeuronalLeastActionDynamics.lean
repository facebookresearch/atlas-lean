/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.NeuronalLeastActionDynamics

/-! # Tests for neuronal least-action dynamics -/

open WantedExt.Biology.NeuronalLeastActionWanted

namespace DomainsTest.Biology.Neuroscience.NeuronalLeastActionDynamics

-- One neuron with linear feedback and no external inputs.
private def feedback (w β : ℝ) : Network 1 0 where
  inputWeights := 0
  recurrentWeights := fun _ _ => w
  transfer := id
  tau := 1
  beta := β
  outputs := Finset.univ
  inputVoltage := fun _ _ => 0
  targetVoltage := fun _ _ => 3

-- Nonzero feedback and nudging both contribute to the output gradient.
example (u : ℝ → Fin 1 → ℝ) (t : ℝ) :
    gradient (feedback 2 2) u t 0 = 3 * u t 0 - 6 := by
  have h := hasDerivAt_lagrangian_update (M := feedback 2 2) (by norm_num [feedback])
    differentiable_id u t 0
  refine h.deriv.trans ?_
  simp only [errorResidual, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp [mismatch, targetError, filteredDrive, feedback, Matrix.mulVec, dotProduct]
  ring

-- At unit feedback and zero nudging the action vanishes even on perturbed paths.
-- The zero trajectory thus supplies a stationary example with the causal boundary condition.
example : ReducedDynamics (feedback 1 0) (fun _ _ => 0) := by
  have hs : IsStationary (feedback 1 0) (fun _ _ => 0) := by
    intro a b _ i h _ _ _
    simpa [action, transformedLagrangian, lagrangian, mismatch, filteredDrive, feedback,
      Matrix.mulVec, dotProduct] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hd := neuronal_least_action_dynamics (feedback 1 0) (fun _ _ => 0) (fun _ _ => 0)
    (by simp [feedback]) (by simp [feedback]) contDiff_id (fun _ => contDiff_const)
    (fun _ => contDiff_const) (fun _ => contDiff_const) (fun _ => contDiff_const)
    (by simp) (by simp [futureFilter]) hs
  obtain ⟨_, _, _, herr, _, _, hinit, _⟩ := hd
  refine (hinit ?_).2
  intro i
  simp only [← fun t => (herr t i).1]
  simp [errorResidual, mismatch, filteredDrive, feedback, Matrix.mulVec, dotProduct]

end DomainsTest.Biology.Neuroscience.NeuronalLeastActionDynamics
