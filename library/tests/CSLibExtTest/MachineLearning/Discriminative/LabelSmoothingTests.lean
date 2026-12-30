/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LabelSmoothing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for label smoothing, for one example with label $0$

* With $K = 1$ class and $0 < \varepsilon \le 1$, the loss is $0$ for every logit vector.
* With $K = 2$ classes and $\varepsilon = 1/2$, the logits $(\log 3, 0)$ reach the floor: the loss
  equals the entropy of the smoothed target $(3/4, 1/4)$.
* With $K = 2$ classes and no smoothing, the loss at the logits $(t, 0)$ is $\log(1 + e^{-t})$.

The first example assumes $0 < \varepsilon \le 1$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.LabelSmoothing

open Real Cslib.MachineLearning.LabelSmoothing

/-- With $K = 1$ class and $0 < \varepsilon \le 1$, the loss is $0$ for every logit vector. -/
example {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (z : Fin 1 → ℝ) : smoothedLoss ε 0 z = 0 := by
  obtain ⟨hH, -, heq⟩ := entropy_le_smoothedLoss hε0 hε1 (0 : Fin 1) z
  rw [heq.2 fun j hj => absurd (Subsingleton.elim j 0) hj, hH]
  simp

/-- With $K = 2$ classes and $\varepsilon = 1/2$, the logits $(\log 3, 0)$ reach the floor: the loss
equals the entropy of the smoothed target $(3/4, 1/4)$. -/
example : smoothedLoss (1 / 2) 0 ![log 3, 0] =
    negMulLog (3 / 4) + negMulLog (1 / 4) := by
  obtain ⟨-, -, heq⟩ := entropy_le_smoothedLoss (C := Fin 2) (ε := 1 / 2) (by norm_num)
    (by norm_num) 0 ![log 3, 0]
  rw [heq.2 fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · simp only [Fintype.card_fin]
      norm_num]
  simp only [Fin.sum_univ_two, smoothedTarget, Fintype.card_fin]
  norm_num

/-- With $K = 2$ classes and no smoothing, the loss at the logits $(t, 0)$ is $\log(1 + e^{-t})$. -/
example (t : ℝ) : smoothedLoss 0 0 ![t, 0] = log (1 + exp (-t)) := by
  simp only [smoothedLoss, smoothedTarget, Fin.sum_univ_two, Fintype.card_fin,
    Cslib.MachineLearning.LogisticRegression.crossEntropy, Real.logSumExp]
  norm_num
  rw [← log_exp t, ← log_div (by positivity) (by positivity), log_exp]
  congr 1
  rw [exp_neg]
  field_simp

end CSLibExtTest.MachineLearning.LabelSmoothing
