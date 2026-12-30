/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.EarlyStoppingSelfConsistency
import Mathlib.Tactic.NormNum

/-!
# Tests for early-stopping self-consistency

Three answers have probabilities $1/2$, $1/4$ and $1/4$, and the windows have $w = 2$ answers, so
that $S = 3/8$.

* For every $N \ge 1$, given an early stop within $N$ windows, the answer of probability $1/2$ is
  returned with probability $2/3$.
* With $N = 1$, an early stop has probability $3/8$.

Each example assumes measurable windows on a probability space, independent, each window a block of
$2$ independent answers of the law above; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.EarlyStoppingSelfConsistency

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.LanguageModels.EarlyStoppingSelfConsistency

-- the law of the answers: `1/2`, `1/4` and `1/4`
private noncomputable def law : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

-- the probability that a window of two answers is unanimous
private theorem sum_law_sq : ∑ a, law a ^ 2 = 3 / 8 := by
  simp [law, Fin.sum_univ_succ]
  norm_num

/-- Given an early stop within $N \ge 1$ windows, the answer of probability $1/2$ is returned with
probability $2/3$. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Fin 2 → Fin 3} (hW : ∀ k, Measurable (W k)) (hind : iIndepFun W P)
    (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, law (y i)) {N : ℕ} (hN : 1 ≤ N) :
    (P[|{ω | ∃ a, StopsWith W N a ω}]).real {ω | StopsWith W N 0 ω} = 2 / 3 := by
  rw [cond_stopsWith hW hind hp (by norm_num) hN 0, sum_law_sq]
  simp [law]
  norm_num

/-- With $N = 1$, an early stop has probability $3/8$. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Fin 2 → Fin 3} (hW : ∀ k, Measurable (W k)) (hind : iIndepFun W P)
    (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, law (y i)) :
    P.real {ω | ∃ j, StopsWith W 1 j ω} = 3 / 8 := by
  rw [(measureReal_stopsWith hW hind hp (by norm_num) 1).2.1, sum_law_sq]
  norm_num

end CSLibExtTest.MachineLearning.LanguageModels.EarlyStoppingSelfConsistency
