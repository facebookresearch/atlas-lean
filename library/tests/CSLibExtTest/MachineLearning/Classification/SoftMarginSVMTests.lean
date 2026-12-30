/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Classification.SoftMarginSVM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Concrete affine SVM programs -/

namespace Cslib.MachineLearning.LogisticSVM

open Matrix

-- The hinge losses are 0 and 6. The weight penalty is 12 and the mean loss is 3.
example : svmSlackCost 3 ![2] (svmHinge !![1; 2] ![1, -1] ![2] 1) = 15 := by
  rw [svmSlackCost_svmHinge _ _ (by decide)]
  norm_num [svmObjective, Fin.sum_univ_two, mulVec, dotProduct, max_def]

-- Opposite labels on identical inputs force a positive minimum mean hinge loss.
private abbrev X : Matrix (Fin 2) (Fin 1) ℝ := 0
private noncomputable abbrev y : Fin 2 → ℝ := ![1, -1]

private lemma labels (i : Fin 2) : y i = -1 ∨ y i = 1 := by
  fin_cases i <;> norm_num [y]

example : HasSVMMargins X y 0 0 ![1, 1] ∧
    ∀ v c ζ, HasSVMMargins X y v c ζ →
      svmSlackCost (d := 1) 1 0 ![1, 1] ≤ svmSlackCost 1 v ζ := by
  apply (isMin_svmSlackCost_iff X y 1 (by decide) (by decide) labels zero_lt_one 0 0 _).2
  constructor
  · intro v c
    norm_num [svmObjective, X, y, Fin.sum_univ_two, dotProduct]
    linarith [le_max_right (0 : ℝ) (1 - c), le_max_right (0 : ℝ) (1 + c), mul_self_nonneg (v 0)]
  · funext i
    fin_cases i <;> norm_num [svmHinge, X, y]

-- Increasing only the second slack preserves feasibility and destroys optimality.
example : HasSVMMargins X y 0 0 ![1, 2] ∧
    ¬ ∀ v c ζ, HasSVMMargins X y v c ζ →
      svmSlackCost (d := 1) 1 0 ![1, 2] ≤ svmSlackCost 1 v ζ := by
  have hf : HasSVMMargins X y 0 0 ![1, 2] := by
    intro i
    fin_cases i <;> norm_num [X, y]
  refine ⟨hf, fun hmin ↦ ?_⟩
  have h := (isMin_svmSlackCost_iff X y 1 (by decide) (by decide) labels zero_lt_one 0 0 _).1
    ⟨hf, hmin⟩
  have he := congrFun h.2 1
  norm_num [svmHinge, X, y] at he

end Cslib.MachineLearning.LogisticSVM
