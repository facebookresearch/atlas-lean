/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.PositionPriorDebiasing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for a judge that prefers some positions

* With three options, the position prior $(9/10, 1/100, 9/100)$ and the preference
  $(1/100, 7/10, 29/100)$, the arithmetic mean over the three cyclic orders gives the option of
  preference $7/10$ less than $0.452$ and the option of preference $29/100$ more than $0.476$.

The example has no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.PositionPrior

open Finset Cslib.MachineLearning.LanguageModels.PositionPrior

/-- With three options, the position prior $(9/10, 1/100, 9/100)$ and the preference
$(1/100, 7/10, 29/100)$, the arithmetic mean over the three cyclic orders gives the option of
preference $7/10$ less than $0.452$ and the option of preference $29/100$ more than $0.476$. -/
example :
    (∑ m, choiceProb ![9 / 10, 1 / 100, 9 / 100] ![1 / 100, 7 / 10, 29 / 100] m 1) / 3 <
      452 / 1000 ∧
    476 / 1000 <
      (∑ m, choiceProb ![9 / 10, 1 / 100, 9 / 100] ![1 / 100, 7 / 10, 29 / 100] m 2) / 3 := by
  simp only [choiceProb, Fin.sum_univ_three]
  norm_num [Fin.ext_iff, Fin.sub_def]

end CSLibExtTest.MachineLearning.LanguageModels.PositionPrior
