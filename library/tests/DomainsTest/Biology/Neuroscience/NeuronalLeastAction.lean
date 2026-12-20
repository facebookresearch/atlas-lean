/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.NeuronalLeastAction

/-! # Tests for the neuronal least-action network definitions -/

open WantedExt.Biology.NeuronalLeastActionWanted

namespace DomainsTest.Biology.Neuroscience.NeuronalLeastAction

-- Non-vacuity witness: one network neuron, which is also the output neuron, and one input
-- neuron; zero weights, identity transfer function, unit time constant, no nudging, and zero
-- input and target voltages.
example : Network 1 1 where
  inputWeights := 0
  recurrentWeights := 0
  transfer := id
  tau := 1
  beta := 0
  outputs := Finset.univ
  inputVoltage := fun _ _ => 0
  targetVoltage := fun _ _ => 0

-- A voltage is its filtered drive plus its mismatch error.
example {n m : ℕ} (M : Network n m) (t : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    v i = filteredDrive M t v i + mismatch M t v i := by
  unfold mismatch
  ring

-- With zero input and recurrent weights, the filtered drive vanishes.
example {n m : ℕ} (M : Network n m) (hIn : M.inputWeights = 0) (hNet : M.recurrentWeights = 0)
    (t : ℝ) (v : Fin n → ℝ) (i : Fin n) : filteredDrive M t v i = 0 := by
  simp [filteredDrive, hIn, hNet]

-- The target error is the target voltage minus the voltage on an output neuron, and 0 elsewhere.
example {n m : ℕ} (M : Network n m) (t : ℝ) (v : Fin n → ℝ) (i : Fin n) (hi : i ∈ M.outputs) :
    targetError M t v i = M.targetVoltage t i - v i := by
  simp [targetError, hi]

example {n m : ℕ} (M : Network n m) (t : ℝ) (v : Fin n → ℝ) (i : Fin n) (hi : i ∉ M.outputs) :
    targetError M t v i = 0 := by
  simp [targetError, hi]

-- Without recurrent weights, the error residual of a neuron outside the output set is its
-- mismatch error.
example {n m : ℕ} (M : Network n m) (hNet : M.recurrentWeights = 0) (u : ℝ → Fin n → ℝ)
    (t : ℝ) (i : Fin n) (hi : i ∉ M.outputs) :
    errorResidual M u t i = mismatch M t (u t) i := by
  simp [errorResidual, targetError, hNet, hi]

end DomainsTest.Biology.Neuroscience.NeuronalLeastAction
