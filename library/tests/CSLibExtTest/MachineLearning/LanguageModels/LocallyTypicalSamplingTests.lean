/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.LocallyTypicalSampling
import Mathlib.Tactic.NormNum

/-!
# Tests for locally typical sampling

The law has one token of probability $0.45$ and $55$ tokens of probability $0.01$.

* At mass $\tau = 1/2$, locally typical sampling does not keep the token of probability $0.45$ and
  keeps each of the $55$ others.
* At mass $\tau = 3/5 > 1 - 0.45$, it keeps the token of probability $0.45$ too.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.TypicalSampling

open Cslib.MachineLearning.LanguageModels.TypicalSampling

-- The weights of the law: `0.45` for `none` and `0.01` for each of the `55` other tokens.
private noncomputable def weight (v : Option (Fin 55)) : ℝ :=
  if v = none then 9 / 20 else 1 / 100

-- The law with one token of probability `0.45` and `55` tokens of probability `0.01`.
private noncomputable def law : PMF (Option (Fin 55)) :=
  PMF.ofFintype (fun v => ENNReal.ofReal (weight v)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => by unfold weight; split_ifs <;> norm_num,
      Fintype.sum_option]
    simp [weight]
    norm_num)

-- The probabilities of the law, as real numbers.
private theorem law_toReal (v : Option (Fin 55)) : (law v).toReal = weight v := by
  simp only [law, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by unfold weight; split_ifs <;> norm_num)

/-- At mass $\tau = 1/2$, the token of probability $0.45$ is not kept and every other token is. -/
example : ¬ IsKept law (1 / 2) none ∧ ∀ v ≠ none, IsKept law (1 / 2) v :=
  not_isKept_top_of_lt_half law none (a := 9 / 20) (b := 1 / 100) (by rw [law_toReal]; rfl)
    (fun v hv => by rw [law_toReal]; simp [weight, hv]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- At mass $\tau = 3/5$, the token of probability $0.45$ is kept. -/
example : IsKept law (3 / 5) none := by
  obtain ⟨h, -, -⟩ := isKept_two_level law none (a := 9 / 20) (b := 1 / 100)
    (by rw [law_toReal]; rfl) (fun v hv => by rw [law_toReal]; simp [weight, hv]) (by norm_num)
    (by norm_num) (3 / 5)
  exact ((h (by norm_num)).1).2 (by norm_num)

end CSLibExtTest.MachineLearning.LanguageModels.TypicalSampling
