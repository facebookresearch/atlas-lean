/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.RankCentrality
import Mathlib.Tactic

/-! # Tests for ranking by a walk toward the winners

* Three items compared once in each pair, with Bradley–Terry fractions for the rewards
  $0, 1, 2$ and $d = 2$: the walk is a stochastic matrix, and every stationary law is
  $e^{i}/(1 + e + e^2)$.
* With the fractions `threeItems`, the law $(15/61, 29/61, 17/61)$ is the only stationary law, it
  ranks item $2$ above item $0$, and item $0$ wins $4/5$ against item $2$ and has the larger mean
  fraction of wins.

The examples assume no hypothesis about the walk; every hypothesis of the theorems is proved, and
the law in the first example is any stationary law. -/

namespace CSLibExtTest.MachineLearning.RankCentrality

open _root_.Cslib.MachineLearning _root_.Cslib.MachineLearning.RankCentrality
open Finset Matrix Real

-- The rewards `0, 1, 2` of three items, for the only prompt.
private def reward : Unit × Fin 3 → ℝ := fun p => (p.2 : ℕ)

-- The walk with Bradley–Terry fractions is a stochastic matrix.
example : walk (fun _ _ => 1) (bradleyTerry reward ()) 2 ∈ rowStochastic ℝ (Fin 3) :=
  walk_mem_rowStochastic (fun _ _ _ => zero_le_one)
    (fun i j _ => (bradleyTerry_pos reward () i j).le)
    (fun i j _ => (bradleyTerry_lt_one reward () i j).le) two_pos
    (fun i => by simp [card_erase_of_mem])

-- Every stationary law is the softmax of the rewards.
example (p : Fin 3 → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hp : p ᵥ* walk (fun _ _ => 1) (bradleyTerry reward ()) 2 = p) :
    p = fun i => exp (reward ((), i)) / ∑ j, exp (reward ((), j)) :=
  stationary_walk_bradleyTerry (fun _ _ _ => zero_le_one) (fun _ _ => rfl) two_pos
    (fun i => by simp [card_erase_of_mem]) (fun _ _ => Relation.ReflTransGen.single one_pos)
    reward () (fun _ _ _ _ => rfl) hp0 hp1 hp

-- The law `(15/61, 29/61, 17/61)` is the only stationary law for `threeItems`.
example : (![15 / 61, 29 / 61, 17 / 61] : Fin 3 → ℝ) ᵥ* walk (fun _ _ => 1) threeItems 2 =
    ![15 / 61, 29 / 61, 17 / 61] :=
  ((stationary_threeItems_iff _).2 rfl).2.2

-- It ranks item `2` above item `0`, although item `0` wins `4/5` against item `2` and has the
-- larger mean fraction of wins.
example : (![15 / 61, 29 / 61, 17 / 61] : Fin 3 → ℝ) 0 < ![15 / 61, 29 / 61, 17 / 61] 2 ∧
    threeItems 0 2 = 4 / 5 ∧
    (threeItems 2 0 + threeItems 2 1) / 2 < (threeItems 0 1 + threeItems 0 2) / 2 := by
  norm_num [threeItems]

end CSLibExtTest.MachineLearning.RankCentrality
