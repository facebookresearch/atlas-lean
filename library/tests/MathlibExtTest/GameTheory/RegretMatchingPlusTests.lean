/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RegretMatchingPlus
import Mathlib.Tactic.NormNum

/-!
# Tests for regret matching+

* Two actions with payoffs `(1, 0)` every round: after the first round, played uniformly, the
  accumulator is `(1/2, 0)`, and the second round plays the first action with probability `1`.
* The regret bound on two actions and payoffs in `[0, 1]`: the cumulative regret against every
  action after `T` rounds is at most `√(2 T)`.
-/

namespace MathlibExtTest.GameTheory.RegretMatchingPlus

open MathlibExt.GameTheory RegretMatchingPlus UnconditionalRegretMatching

/-- The payoff vector `(1, 0)` in every round. -/
def oneZero : ℕ → Fin 2 → ℝ := fun _ => ![1, 0]

-- After the first round the accumulator is `(1/2, 0)`.
theorem rmPlus_oneZero_one : rmPlus oneZero 1 0 = 1 / 2 ∧ rmPlus oneZero 1 1 = 0 := by
  constructor <;> norm_num [rmPlus, oneZero, urm, Fin.sum_univ_two]

-- The second round plays the first action with probability `1`.
example : urm (WithLp.toLp 2 (rmPlus oneZero 1)) 0 = 1 := by
  simp only [urm, Fin.sum_univ_two, rmPlus_oneZero_one.1, rmPlus_oneZero_one.2]
  norm_num

example (u : ℕ → Fin 2 → ℝ) (hu : ∀ t b, 0 ≤ u t b ∧ u t b ≤ 1) (T : ℕ) (a : Fin 2) :
    ∑ t ∈ Finset.range T, (u t a - ∑ c, urm (WithLp.toLp 2 (rmPlus u t)) c * u t c) ≤
      √(2 * T) := by
  have h := (rmPlus_regret_le u hu T a).2.2.2.2
  simpa using h

end MathlibExtTest.GameTheory.RegretMatchingPlus
