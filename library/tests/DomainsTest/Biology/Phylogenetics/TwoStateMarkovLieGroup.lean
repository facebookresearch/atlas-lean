/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TwoStateMarkovLieGroup
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-state general Markov model

Concrete matrices: the determinant and the identity component, the exponential of a rate matrix
in closed form, and the factorization of a stochastic matrix into a binary-symmetric evolution
and a perturbation.
-/

open Matrix
open Domains.Biology.Phylogenetics.TwoStateMarkovLieGroup

namespace DomainsTest.Biology.Phylogenetics.TwoStateMarkovLieGroup

/-! ### A stochastic matrix of positive determinant

`M = markov (1/4) (1/2)`, with determinant `1/4`. -/

noncomputable def M : Matrix (Fin 2) (Fin 2) ℝ := markov (1 / 4) (1 / 2)

example : M.det = 1 / 4 := by
  rw [M, det_markov]
  norm_num

example : M ∈ markovMatricesPos := by
  refine ⟨hasUnitColumns_markov _ _, ?_⟩
  rw [M, det_markov]
  norm_num

/-- The entries of `M`: `1 - a`, `a`, `b` and `1 - b` for `a = 1/4` and `b = 1/2`. -/
example : M 0 0 = 3 / 4 ∧ M 1 0 = 1 / 4 ∧ M 0 1 = 1 / 2 ∧ M 1 1 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [M, markov] <;> norm_num

/-- `M` is not symmetric, so it is not a binary-symmetric transition matrix. -/
example : M 1 0 ≠ M 0 1 := by
  simp [M, markov]

/-! ### The identity component -/

/-- A matrix of negative determinant: `markov (3/4) (1/2)`, with determinant `-1/4`. -/
example : (markov (3 / 4) (1 / 2)).det = -(1 / 4) := by
  rw [det_markov]
  norm_num

example : markov (3 / 4) (1 / 2) ∉ markovMatricesPos := by
  rintro ⟨-, h⟩
  rw [det_markov] at h
  norm_num at h

/-- The swap matrix carries a matrix of positive determinant to one of negative determinant. -/
example : swapMul (markov (1 / 4) (1 / 2)) ∈ {N | HasUnitColumns N ∧ N.det < 0} := by
  rw [← swapMul_image_markovMatricesPos]
  refine ⟨markov (1 / 4) (1 / 2), ⟨hasUnitColumns_markov _ _, ?_⟩, rfl⟩
  rw [det_markov]
  norm_num

/-! ### Exponentials of rate matrices -/

/-- The rate matrix with `α = β = 0` exponentiates to the identity. -/
example : NormedSpace.exp (generator 0 0) = markov 0 0 := by
  rw [exp_generator]
  norm_num

/-- The determinant of an exponential is `e^{-(α + β)}`. -/
example : (NormedSpace.exp (generator 1 1)).det = Real.exp (-2) := by
  rw [det_exp_generator]
  norm_num

/-- With `α + β = 0` the exponential is a perturbation matrix: `exp (generator s (-s)) = h_s`. -/
example (s : ℝ) : NormedSpace.exp (generator s (-s)) = perturb s := by
  rw [exp_generator, perturb]
  norm_num [expCoeff]

/-! ### The Lie algebra -/

/-- The bracket of the two elementary rate matrices. -/
example : generator 1 0 * generator 0 1 - generator 0 1 * generator 1 0 =
    generator 1 0 - generator 0 1 := by
  rw [generator_bracket]
  norm_num

/-- `L₁ - L₂` squares to zero, so `h_s = 1 + s (L₁ - L₂)`. -/
example (s : ℝ) : perturb s = 1 + s • (generator 1 0 - generator 0 1) :=
  perturb_eq_one_add_smul s

/-! ### The factorization -/

/-- For `M` the perturbation parameter is `s = (1/4 - 1/2) / (2 · 1/4) = -1/2`. -/
example : (M 1 0 - M 0 1) / (2 * M.det) = -(1 / 2) := by
  rw [M, det_markov, markov_apply_one_zero, markov_apply_zero_one]
  norm_num

/-- `M` factors as the binary-symmetric evolution of determinant `1/4` and that perturbation. -/
example : M = NormedSpace.exp (generator (-Real.log M.det / 2) (-Real.log M.det / 2)) *
    perturb ((M 1 0 - M 0 1) / (2 * M.det)) := by
  have hM : M ∈ markovMatricesPos := by
    refine ⟨hasUnitColumns_markov _ _, ?_⟩
    rw [M, det_markov]
    norm_num
  exact (factorization_two_state hM).2.1

/-- `M` is stochastic, so its parameter obeys the bound. -/
example : |(M 1 0 - M 0 1) / (2 * M.det)| ≤ (Real.exp (-Real.log M.det) - 1) / 2 := by
  have hM : M ∈ markovMatricesPos := by
    refine ⟨hasUnitColumns_markov _ _, ?_⟩
    rw [M, det_markov]
    norm_num
  refine ((factorization_two_state hM).2.2).1 ⟨?_, ?_⟩ <;> simp [M, markov]

end DomainsTest.Biology.Phylogenetics.TwoStateMarkovLieGroup
