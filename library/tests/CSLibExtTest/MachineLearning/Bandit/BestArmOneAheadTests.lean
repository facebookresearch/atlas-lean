/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.BestArmOneAhead
import Mathlib.Tactic.NormNum

/-!
# Tests for finding the best of K coins when one is ahead by ε

* With $K = 11$ coins and $\varepsilon = 1/4$, the characteristic time is at least $60$.
* With $K = 101$ coins and $\varepsilon = 1/10$, a procedure with error at most $\delta$ on every
  Bernoulli instance takes at least $3750\,\mathrm{kl}(\delta, 1 - \delta)$ samples on average.

The second example assumes such a procedure and $0 < \delta < 1/2$; every other hypothesis is
proved.
-/

open MeasureTheory Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.BestArmOneAhead
open MathlibExt.InformationTheory (binaryRelativeEntropy)

namespace CSLibExtTest.MachineLearning.Bandit.BestArmOneAhead

-- Eleven coins, one ahead by 1/4.
example : ENNReal.ofReal 60 ≤
    (oneAhead 11 (ε := 1 / 4) (by norm_num) (by norm_num)).characteristicTime := by
  have h := ofReal_le_characteristicTime (K := 11) (by norm_num) (ε := 1 / 4) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
  exact h

-- A hundred and one coins, one ahead by 1/10.
example {π : Policy 101} {τ : Trajectory 101 → WithTop ℕ} {recommend : Trajectory 101 → Fin 101}
    {δ : unitInterval} (ok : IsCorrectBernoulliIdentification π τ recommend δ)
    (h0 : 0 < (δ : ℝ)) (hhalf : (δ : ℝ) < 1 / 2) :
    ENNReal.ofReal 3750 * binaryRelativeEntropy δ (unitInterval.symm δ) ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw
        (oneAhead 101 (ε := 1 / 10) (by norm_num) (by norm_num)).bandit π := by
  have h := ofReal_mul_le_expectedStop (K := 101) (by norm_num) (ε := 1 / 10) (by norm_num)
    (by norm_num) ok h0 hhalf
  norm_num at h ⊢
  exact h

end CSLibExtTest.MachineLearning.Bandit.BestArmOneAhead
