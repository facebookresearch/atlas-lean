/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovWordCollision
/-!
# Tests for collision bounds for finite Markov words

A three-state stochastic matrix has a nonconstant positive eigenvector for its
entrywise square with eigenvalue `1 / 2`. The uniform bounds constrain their
constants at exponent zero and hold at every positive exponent.

Reference: Arratia and Waterman, *An Erdős–Rényi law with shifts* (1985),
Theorem 3, equation (9).
-/

namespace MathlibExtTest.Probability.MarkovWordCollision

open scoped Matrix

private noncomputable def transition : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 1 / 3, 0, 2 / 3]

private def eigenvector : Fin 3 → ℝ := ![1, 1, 2]

private theorem transition_stochastic : transition ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [transition]
  · intro i
    fin_cases i <;> norm_num [transition, Fin.sum_univ_succ]

private theorem eigenvector_positive (i : Fin 3) : 0 < eigenvector i := by
  fin_cases i <;> norm_num [eigenvector]

private theorem transition_eigenvector :
    Matrix.of (fun i j => (transition i j) ^ 2) *ᵥ eigenvector = (1 / 2 : ℝ) • eigenvector := by
  ext i
  fin_cases i <;>
    norm_num [transition, eigenvector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

example :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j => (transition i j) ^ 2)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ (n : ℕ) (i : Fin 3),
      c * (1 / 2 : ℝ) ^ (n + 1) ≤ ((Q ^ (n + 1)) *ᵥ fun _ => (1 : ℝ)) i ∧
        ((Q ^ (n + 1)) *ᵥ fun _ => (1 : ℝ)) i ≤ C * (1 / 2 : ℝ) ^ (n + 1) := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    MathlibExt.Probability.MarkovWordCollision.squaredTransition_pow_mulVec_one_bounds
      transition transition_stochastic (1 / 2) (by norm_num) eigenvector
      eigenvector_positive transition_eigenvector
  refine ⟨c, C, hc, hC, ?_, ?_, fun n i => h (n + 1) i⟩
  · simpa using (h 0 (0 : Fin 3)).1
  · simpa using (h 0 (0 : Fin 3)).2

example :
    (Matrix.of (fun i j => (transition i j) ^ 2) *ᵥ fun _ => (1 : ℝ)) (2 : Fin 3) = 5 / 9 := by
  norm_num [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end MathlibExtTest.Probability.MarkovWordCollision
