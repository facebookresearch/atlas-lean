/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.DataMixture
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for splitting a data budget over domains

* For two domains with the constants $1$ and $8$ and the common exponent $1/2$, the best split of a
  budget $N = 1$ is $(1/5, 4/5)$, with the least loss $5^{3/2}$.

The example has no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.DataMixture

open Finset Cslib.MachineLearning.LanguageModels.DataMixture

-- the constants raised to the power `2/3`
private theorem eight_rpow : (8 : ℝ) ^ (1 / (1 + 1 / 2) : ℝ) = 4 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- For two domains with the constants $1$ and $8$ and the common exponent $1/2$, the best split of
a budget $N = 1$ is $(1/5, 4/5)$, with the least loss $5^{3/2}$. -/
example :
    IsMinOn (mixLoss ![1, 8] (fun _ => 1 / 2) 1)
      {w : Fin 2 → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} ![1 / 5, 4 / 5] ∧
    mixLoss ![1, 8] (fun _ => 1 / 2) 1 ![1 / 5, 4 / 5] = 5 ^ (1 + 1 / 2 : ℝ) := by
  obtain ⟨-, hmin, hval⟩ := common_exponent (ι := Fin 2) (c := ![1, 8])
    (fun i => by fin_cases i <;> norm_num) (α := 1 / 2) (by norm_num) (N := 1) one_pos
  have hS : ∑ i : Fin 2, (![1, 8] : Fin 2 → ℝ) i ^ (1 / (1 + 1 / 2) : ℝ) = 5 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, eight_rpow]
    norm_num
  have hw : (fun i => (![1, 8] : Fin 2 → ℝ) i ^ (1 / (1 + 1 / 2) : ℝ) /
      ∑ i : Fin 2, (![1, 8] : Fin 2 → ℝ) i ^ (1 / (1 + 1 / 2) : ℝ)) = ![1 / 5, 4 / 5] := by
    rw [hS]
    funext i
    fin_cases i
    · simp
    · norm_num
  rw [hw] at hmin hval
  refine ⟨hmin, ?_⟩
  rw [hval, hS]
  simp

end CSLibExtTest.MachineLearning.LanguageModels.DataMixture
