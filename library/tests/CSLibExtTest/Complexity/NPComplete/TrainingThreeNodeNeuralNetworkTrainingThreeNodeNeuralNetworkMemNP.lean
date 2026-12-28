/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkTrainingThreeNodeNeuralNetworkMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for TRAINING A 3-NODE NEURAL NETWORK in NP

The membership theorem, a yes-instance, two no-instances (contradictory labels, and a malformed
example), and the resulting NP certificate statement for the yes-instance.
-/

open MetaMathlibExt.BitstringEncoding
open Cslib.MachineLearning.Perceptron (sign)

namespace MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork

/-- One input: the input `1` is positive and the input `0` is negative. -/
private def sample : TrainingThreeNodeNeuralNetworkInstance :=
  (1, [([true], true), ([false], false)])

/-- Both hidden nodes test `x₁ > 1/2`, and the output node takes their conjunction. -/
private theorem sample_yes : trainingThreeNodeNeuralNetworkDec (bitEncode sample) = true := by
  simp only [trainingThreeNodeNeuralNetworkDec, sample, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ![1], ![1], 1 / 2, 1 / 2, ![1, 1], 0, ?_⟩
  intro e he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl <;>
    norm_num [output, threshold, inputs, dotProduct, sign, Fin.sum_univ_two]

/-- The same input with both labels is never consistent with any network. -/
example : trainingThreeNodeNeuralNetworkDec
    (bitEncode ((0, [([], true), ([], false)]) : TrainingThreeNodeNeuralNetworkInstance)) =
      false := by
  simp only [trainingThreeNodeNeuralNetworkDec, bitDecode_bitEncode, decide_eq_false_iff_not,
    not_and]
  rintro - ⟨a₁, a₂, t₁, t₂, c, c₀, h⟩
  have h1 := h ([], true) (by simp)
  have h2 := h ([], false) (by simp)
  dsimp only at h1 h2
  have h3 := h1.symm.trans h2
  norm_num [sign] at h3

/-- An example with the wrong number of inputs makes the instance malformed. -/
example : trainingThreeNodeNeuralNetworkDec
    (bitEncode ((1, [([], true)]) : TrainingThreeNodeNeuralNetworkInstance)) = false := by
  simp [trainingThreeNodeNeuralNetworkDec, bitDecode_bitEncode, WellFormed]

/-- The membership theorem. -/
example : trainingThreeNodeNeuralNetworkDec ∈ Cslib.Complexity.NP :=
  trainingThreeNodeNeuralNetwork_mem_NP

/-- A yes-instance therefore has a polynomially bounded certificate. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode sample).length ∧
      R (bitEncode sample, w) = true := by
  obtain ⟨p, R, -, hR⟩ := trainingThreeNodeNeuralNetwork_mem_NP
  obtain ⟨w, hw, hRw⟩ := (hR (bitEncode sample)).mp sample_yes
  exact ⟨p, R, w, hw, hRw⟩

end MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork
