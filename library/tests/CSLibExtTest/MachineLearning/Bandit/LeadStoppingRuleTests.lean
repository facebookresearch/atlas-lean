/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.LeadStoppingRule
import Mathlib.Tactic.NormNum

/-!
# Tests for the rule that stops when one variant leads by m

* For success rates $3/5$ and $2/5$, so that $u = 9/25$ and $v = 4/25$, and $m = 5$, the worse
  variant is chosen with probability $1024/60073$ and the mean length is $1450625/60073$ pairs.
* For $u = v = 1/4$ and $m = 5$ the mean length is $50$ pairs.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.Bandit.LeadStoppingRule

open MeasureTheory Cslib.MachineLearning.Bandit.LeadStoppingRule

/-- For success rates $3/5$ and $2/5$ and $m = 5$, the worse variant is chosen with probability
$1024/60073$ and the mean length is $1450625/60073$ pairs. -/
example : (leadLaw 5 (u := 9 / 25) (v := 4 / 25) (by norm_num) (by norm_num) (by norm_num)
      {ω | ∃ n : ℕ, stopTime 5 ω = n ∧ (ω n : ℕ) = 0}).toReal = 1024 / 60073 ∧
    (∫⁻ ω, (stopTime 5 ω : ENNReal) ∂leadLaw 5 (u := 9 / 25) (v := 4 / 25) (by norm_num)
      (by norm_num) (by norm_num)).toReal = 1450625 / 60073 := by
  refine ⟨?_, ?_⟩
  · rw [(leadLaw_stops_behind (by norm_num) _ _ _ (by norm_num)).2]
    norm_num
  · rw [(lintegral_stopTime (by norm_num) _ _ _ (by norm_num)).2.1 (by norm_num)]
    norm_num

/-- For $u = v = 1/4$ and $m = 5$ the mean length is $50$ pairs. -/
example : (∫⁻ ω, (stopTime 5 ω : ENNReal) ∂leadLaw 5 (u := 1 / 4) (v := 1 / 4) (by norm_num)
      (by norm_num) (by norm_num)).toReal = 50 := by
  rw [(lintegral_stopTime (by norm_num) _ _ _ (by norm_num)).2.2 rfl]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.LeadStoppingRule
