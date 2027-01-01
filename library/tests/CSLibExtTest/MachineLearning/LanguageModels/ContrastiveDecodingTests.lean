/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.ContrastiveDecoding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for contrastive decoding against a tempered copy of the expert

* For the expert law $(6/10, 3/10, 1/10)$ and $\alpha = 1/10$, with an amateur proportional to
  $p_E^{1/2}$, the token of probability $6/10$ is plausible and has the largest score among the
  plausible tokens.
* With an amateur proportional to $p_E^2$, the token of probability $1/10$ is plausible and has the
  largest score among the plausible tokens.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.ContrastiveDecoding

open Real Finset Cslib.MachineLearning.LanguageModels.ContrastiveDecoding

-- the expert law `(6/10, 3/10, 1/10)`
private noncomputable def pE : Fin 3 → ℝ := ![6 / 10, 3 / 10, 1 / 10]

private theorem pE_pos (v : Fin 3) : 0 < pE v := by fin_cases v <;> simp [pE]

/-- With an amateur proportional to $p_E^{1/2}$, the token of probability $6/10$ is plausible and
has the largest score among the plausible tokens. -/
example : 0 ∈ plausible (1 / 10) pE ∧ ∀ w ∈ plausible (1 / 10) pE,
    score pE (softmax fun u => 1 / 2 * log (pE u)) w ≤
      score pE (softmax fun u => 1 / 2 * log (pE u)) 0 :=
  (isMaxOn_plausible_iff pE_pos (by norm_num) (by norm_num) 0).2 fun w => by
    fin_cases w <;> simp [pE] <;> norm_num

/-- With an amateur proportional to $p_E^2$, the token of probability $1/10$ is plausible and has
the largest score among the plausible tokens. -/
example : 2 ∈ plausible (1 / 10) pE ∧ ∀ w ∈ plausible (1 / 10) pE,
    score pE (softmax fun u => 2 * log (pE u)) w ≤
      score pE (softmax fun u => 2 * log (pE u)) 2 := by
  refine ⟨?_, ((isMaxOn_score_iff pE_pos (plausible (1 / 10) pE) 2).2 (by norm_num)).2
    fun w _ => ?_⟩
  · simp only [plausible, mem_filter, mem_univ, true_and]
    intro w; fin_cases w <;> simp [pE] <;> norm_num
  · fin_cases w <;> simp [pE] <;> norm_num

end CSLibExtTest.MachineLearning.LanguageModels.ContrastiveDecoding
