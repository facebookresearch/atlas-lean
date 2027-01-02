/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.MusicalChairs
import Mathlib.Tactic.NormNum

/-!
# Tests for players settling on distinct arms

* Two players, two arms: after one round with draws $0, 1$ both have settled, on the arms $0$ and
  $1$; after one round with draws $0, 0$ neither has.
* One player, one arm: after one round the player has settled with probability $1$.
* Two players, $4$ arms: $q = (3/4)(3/4) = 9/16$, so after $10$ rounds the probability that a
  player has not settled is at most $2 (7/16)^{10}$.

Every hypothesis of the statements is proved.
-/

open ProbabilityTheory Cslib.MachineLearning.Bandit.MusicalChairs

namespace CSLibExtTest.MachineLearning.Bandit.MusicalChairs

-- Different draws: both players settle.
example : settleAfter (fun _ : Fin 1 => (![0, 1] : Fin 2 → Fin 2)) = ![some 0, some 1] := by
  decide

-- The same draw: nobody settles.
example : settleAfter (fun _ : Fin 1 => (![0, 0] : Fin 2 → Fin 2)) = ![none, none] := by
  decide

-- One player and one arm settle in one round.
example : (uniformOn (Set.univ : Set (Fin 1 → Fin 1 → Fin 1))
    {ω | ∃ p, settleAfter ω p = none}).toReal ≤ 0 := by
  have h := uniformOn_exists_unsettled_le (N := 1) (K := 1) le_rfl le_rfl 1
  refine h.trans ?_
  norm_num

-- Two players and 4 arms after 10 rounds.
example : (uniformOn (Set.univ : Set (Fin 10 → Fin 2 → Fin 4))
    {ω | ∃ p, settleAfter ω p = none}).toReal ≤ 2 * (7 / 16) ^ 10 := by
  have h := uniformOn_exists_unsettled_le (N := 2) (K := 4) (by norm_num) (by norm_num) 10
  norm_num at h ⊢
  linarith

end CSLibExtTest.MachineLearning.Bandit.MusicalChairs
