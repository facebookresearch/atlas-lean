/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.PassAtKCoverage
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for pass@k over several questions

Two questions of weight $1/2$ and two strategies shared by the questions: $A$ solves the first
question surely and the second never, $B$ solves each with probability $0.45$.

* The law that plays $A$ with probability $\lambda \in [0, 1]$ has mean pass@1 $0.45 + 0.05\lambda$,
  at most $0.5$, with equality only for $\lambda = 1$, the strategy $A$.
* For every $k \ge 2$, the uniform law, with successes $0.725$ and $0.225$, has a larger mean pass@k
  than $A$, whose mean pass@k is $1/2$.

The first example assumes $\lambda \le 1$, the second $k \ge 2$.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.PassAtKCoverage

open Cslib.MachineLearning.VerifiableRewards

/-- The law that plays $A$ with probability $\lambda \in [0, 1]$ has mean pass@1
$0.45 + 0.05\lambda$, at most $0.5$, with equality only for $\lambda = 1$. -/
example (l : ℝ) (h1 : l ≤ 1) :
    (passAtK 1 (l * 1 + (1 - l) * (45 / 100)) + passAtK 1 (l * 0 + (1 - l) * (45 / 100))) / 2 =
      45 / 100 + 5 / 100 * l ∧
    45 / 100 + 5 / 100 * l ≤ 1 / 2 ∧ (45 / 100 + 5 / 100 * l = 1 / 2 ↔ l = 1) := by
  refine ⟨by simp only [passAtK]; ring, by linarith, ⟨fun h => by linarith, fun h => by
    rw [h]; norm_num⟩⟩

/-- For every $k \ge 2$, the uniform law, with successes $0.725$ and $0.225$, has a larger mean
pass@k than $A$, whose mean pass@k is $1/2$. -/
example (k : ℕ) (hk : 2 ≤ k) :
    (passAtK k 1 + passAtK k 0) / 2 = 1 / 2 ∧
      1 / 2 < (passAtK k (725 / 1000) + passAtK k (225 / 1000)) / 2 := by
  have hk0 : k ≠ 0 := by omega
  refine ⟨by simp [passAtK, zero_pow hk0], ?_⟩
  simp only [passAtK]
  have h1 : (1 - 725 / 1000 : ℝ) ^ k ≤ (1 - 725 / 1000) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (1 - 225 / 1000 : ℝ) ^ k ≤ (1 - 225 / 1000) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  norm_num at h1 h2 ⊢
  linarith

end CSLibExtTest.MachineLearning.VerifiableRewards.PassAtKCoverage
