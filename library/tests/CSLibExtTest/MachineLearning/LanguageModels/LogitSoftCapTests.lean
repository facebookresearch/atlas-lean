/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.LogitSoftCap

/-!
# Tests for logit soft-capping

* For $n = 2$ tokens and $c = 1$, every probability of the capped logits lies strictly between
  $1/(1 + e^2)$ and $1/(1 + e^{-2})$.
* For $n = 2$ tokens and $c = 1$, the cross-entropy of the capped logits stays above
  $\log(1 + e^{-2})$, which is positive.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.LogitSoftCap

open Real Cslib.MachineLearning.LogisticRegression Cslib.MachineLearning.LanguageModels.LogitSoftCap

/-- For $n = 2$ tokens and $c = 1$, every probability of the capped logits lies strictly between
$1/(1 + e^2)$ and $1/(1 + e^{-2})$. -/
example (z : Fin 2 → ℝ) (i : Fin 2) :
    1 / (1 + exp 2) < softmax (fun j => cap 1 (z j)) i ∧
      softmax (fun j => cap 1 (z j)) i < 1 / (1 + exp (-2)) := by
  have h := softmax_cap_mem one_pos (by simp) z i
  norm_num at h
  rw [one_div, one_div]
  exact h

/-- For $n = 2$ tokens and $c = 1$, the cross-entropy of the capped logits stays above
$\log(1 + e^{-2})$, which is positive. -/
example (z : Fin 2 → ℝ) (y : Fin 2) :
    0 < log (1 + exp (-2)) ∧ log (1 + exp (-2)) < crossEntropy y (fun j => cap 1 (z j)) := by
  have h := (crossEntropy_cap one_pos (by simp) y).1 z
  norm_num at h
  exact ⟨log_pos (by linarith [exp_pos (-2)]), h⟩

end CSLibExtTest.MachineLearning.LanguageModels.LogitSoftCap
