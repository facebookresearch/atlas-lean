/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.EpsilonGreedyBest
import Mathlib.Tactic

/-!
# Tests for the best policy to explore around

* The cliff with $\varepsilon = 1/2$: the $\varepsilon$-greedy version of the risky policy is worth
  $3/16$ less at the start than that of the safe policy.
* The cliff with $\varepsilon = 1/10$: the risky version is worth $9/80$ more.
* The cliff with $\varepsilon = 0$: the difference is $1/4$, and with $\varepsilon = 1/5$ and
  $\varepsilon = 1$ it is $0$.
* The best $\varepsilon$-greedy version in the cliff, for $\varepsilon = 1/2$, has at the start at
  least the value of the version of the safe policy.

Every hypothesis is proved.
-/

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.EpsilonGreedy

namespace CSLibExtTest.Algorithms.Lean.MDP.EpsilonGreedyBest

-- `ε = 1/2`: the risky version is worth `3/16` less at the start.
example : stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy (1 / 2) (by norm_num) (by norm_num) risky) 0 -
    stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy (1 / 2) (by norm_num) (by norm_num) safe) 0 = -3 / 16 := by
  rw [cliff_example.2.2.1 (1 / 2) (by norm_num) (by norm_num)]
  norm_num

-- `ε = 1/10`: the risky version is worth `9/80` more.
example : stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy (1 / 10) (by norm_num) (by norm_num) risky) 0 -
    stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy (1 / 10) (by norm_num) (by norm_num) safe) 0 = 9 / 80 := by
  rw [cliff_example.2.2.1 (1 / 10) (by norm_num) (by norm_num)]
  norm_num

-- `ε = 0`: the risky version is worth `1/4` more.
example : stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy 0 (by norm_num) (by norm_num) risky) 0 -
    stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy 0 (by norm_num) (by norm_num) safe) 0 = 1 / 4 := by
  rw [cliff_example.2.2.1 0 (by norm_num) (by norm_num)]
  norm_num

-- `ε = 1/5`: the two values are equal.
example : stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy (1 / 5) (by norm_num) (by norm_num) risky) 0 =
    stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy (1 / 5) (by norm_num) (by norm_num) safe) 0 := by
  have h := cliff_example.2.2.1 (1 / 5) (by norm_num) (by norm_num)
  norm_num at h
  linarith

-- `ε = 1`: the two values are equal.
example : stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy 1 (by norm_num) (by norm_num) risky) 0 =
    stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy 1 (by norm_num) (by norm_num) safe) 0 := by
  have h := cliff_example.2.2.1 1 (by norm_num) (by norm_num)
  norm_num at h
  linarith

-- `ε = 1/2`: the best ε-greedy version is at least as good at the start as the safe one.
example : stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy (1 / 2) (by norm_num) (by norm_num) safe) 0 ≤
    stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
      (epsGreedy (1 / 2) (by norm_num) (by norm_num) (greedy (exploreMDP cliff (1 / 2)) (1 / 2)
        (optimalValue (exploreMDP cliff (1 / 2)) (1 / 2)
          (exploreMDP_stochastic cliff_stochastic (by norm_num) (by norm_num))
          (by norm_num) (by norm_num)))) 0 := by
  have h := epsGreedy_optimal cliff_stochastic (γ := 1 / 2) (by norm_num) (by norm_num)
    (ε := 1 / 2) (by norm_num) (by norm_num)
  rw [h.2]
  exact h.1 safe 0

end CSLibExtTest.Algorithms.Lean.MDP.EpsilonGreedyBest
