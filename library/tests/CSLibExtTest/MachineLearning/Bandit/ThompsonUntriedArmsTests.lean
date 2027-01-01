/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ThompsonUntriedArms
import Mathlib.Tactic

/-!
# Tests for Thompson sampling against untried arms

* After one success in one pull of arm 0 against one untried arm, Thompson sampling plays arm 0
  with probability $2/3$.
* After one failure in one pull of arm 0 against one untried arm, it plays arm 0 with probability
  $1/3$.
* After three successes in three pulls of arm 0 against $4$ untried arms, it plays arm 0 with
  probability $1/2$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonUntriedArms

open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.ThompsonUntriedArms
open scoped ENNReal

/-- After one success in one pull of arm 0 against one untried arm, Thompson sampling plays
arm 0 with probability $2/3$. -/
example : (thompsonSampling.kernel 1 (fun _ => ((0 : Fin 2), (1 : ℝ)))) {0} = 2 / 3 := by
  rw [thompsonSampling_apply_of_untried_two _ _ (fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · simp [pullCount])]
  simp [successCount, pullCount]

/-- After one failure in one pull of arm 0 against one untried arm, Thompson sampling plays
arm 0 with probability $1/3$. -/
example : (thompsonSampling.kernel 1 (fun _ => ((0 : Fin 2), (0 : ℝ)))) {0} = 1 / 3 := by
  rw [thompsonSampling_apply_of_untried_two _ _ (fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · simp [pullCount])]
  simp [successCount, pullCount]

/-- After three successes in three pulls of arm 0 against $4$ untried arms, Thompson sampling
plays arm 0 with probability $1/2$. -/
example : (thompsonSampling.kernel 3 (fun _ => ((0 : Fin 5), (1 : ℝ)))) {0} = 1 / 2 := by
  rw [thompsonSampling_apply_of_untried _ _ (fun j hj => by
    simp [pullCount, Ne.symm hj])]
  simp [successCount, pullCount, Finset.prod_range_succ]
  norm_num
  refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).1 ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.ThompsonUntriedArms
