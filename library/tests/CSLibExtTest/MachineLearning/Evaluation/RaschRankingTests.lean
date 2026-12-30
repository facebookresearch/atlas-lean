/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Evaluation.RaschRanking
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the ranking by Rasch abilities

* On three items of any difficulties, a maximum-likelihood ability of the pattern with one right
  answer is below one of the pattern with two right answers.
* In the example of different item sets, the ability $\log 3 - 1$ of the accuracy $3/4$ is below
  the ability $2$ of the accuracy $1/2$.

The first example assumes maximum-likelihood abilities $t$ and $t'$ of the two patterns.
-/

namespace CSLibExtTest.MachineLearning.Evaluation.RaschRanking

open MathlibExt.Probability.Statistics.Measurement Cslib.MachineLearning.Evaluation.RaschRanking

/-- On three items of any difficulties, a maximum-likelihood ability of the pattern with one right
answer is below one of the pattern with two right answers. -/
example (b : Fin 3 → ℝ) {t t' : ℝ}
    (ht : IsMaxOn (twoPLAbilityLogLikelihood (fun _ => 1) b ![true, false, false]) Set.univ t)
    (ht' : IsMaxOn (twoPLAbilityLogLikelihood (fun _ => 1) b ![true, true, false]) Set.univ t') :
    t < t' := by
  rw [lt_iff_card_lt b ht ht']
  decide

/-- In the example of different item sets, the ability $\log 3 - 1$ of the accuracy $3/4$ is below
the ability $2$ of the accuracy $1/2$. -/
example : Real.log 3 - 1 < 2 := by
  have := reversal
  have h3 : Real.log 3 < 3 := by
    have := Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  linarith

end CSLibExtTest.MachineLearning.Evaluation.RaschRanking
