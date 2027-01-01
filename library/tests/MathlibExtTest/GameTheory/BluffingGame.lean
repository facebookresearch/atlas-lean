/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BluffingGame
import Mathlib.Tactic

/-! # Tests for the bluffing game

The examples give the payoff of the first player at the equilibrium, $1/3$ with stake $1$ and bet
$1$ and $1/2$ with a bet of the size of the pot, the same payoff for the first player whether the
second player calls or folds with probability $1$ against the first player's strategy, a profile
that is not an equilibrium, and the payoff $-ab/(2a + b)$ of the second player at the equilibrium.
The last example assumes $a, b > 0$; every other hypothesis is proved. -/

open MathlibExt.GameTheory.BluffingGame
open MathlibExt.GameTheory.ExtensiveFormGame (IsBehavioralNash)

namespace MathlibExtTest.GameTheory.BluffingGame

/-- With stake $1$ and bet $1$, the two strategies, which bluff with probability $1/3$ and call with
probability $2/3$, give the first player $1/3$. -/
example : (bluffingGame 1 1).expectedPayoff ((bluffingGame 1 1).behaviorDistribution
    (Fin.cons (firstStrategy 1 1 zero_le_one zero_le_one)
      (Fin.cons (secondStrategy 1 1 zero_le_one zero_le_one) finZeroElim))) 0 = 1 / 3 := by
  rw [(isBehavioralNash_bluffingGame one_pos one_pos).2]
  norm_num

/-- With stake $1$ and a bet $2$ of the size of the pot, the two strategies give the first player
$1/2$. -/
example : (bluffingGame 1 2).expectedPayoff ((bluffingGame 1 2).behaviorDistribution
    (Fin.cons (firstStrategy 1 2 zero_le_one zero_le_two)
      (Fin.cons (secondStrategy 1 2 zero_le_one zero_le_two) finZeroElim))) 0 = 1 / 2 := by
  rw [(isBehavioralNash_bluffingGame one_pos two_pos).2]
  norm_num

/-- Against the first player's strategy with stake $1$ and bet $1$, the first player expects $1/3$
whether the second player calls with probability $1$ or folds with probability $1$. -/
example :
    (bluffingGame 1 1).expectedPayoff ((bluffingGame 1 1).behaviorDistribution
      (Fin.cons (firstStrategy 1 1 one_pos.le one_pos.le)
        (Fin.cons (fun _ => PMF.pure true) finZeroElim))) 0 = 1 / 3 ∧
    (bluffingGame 1 1).expectedPayoff ((bluffingGame 1 1).behaviorDistribution
      (Fin.cons (firstStrategy 1 1 one_pos.le one_pos.le)
        (Fin.cons (fun _ => PMF.pure false) finZeroElim))) 0 = 1 / 3 := by
  have h1 := (bluffingGame_guarantees (a := 1) (b := 1) one_pos one_pos).1 fun _ => PMF.pure true
  have h2 := (bluffingGame_guarantees (a := 1) (b := 1) one_pos one_pos).1 fun _ => PMF.pure false
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- With stake $1$ and bet $1$, the profile in which the first player bets with both cards and the
second player calls, each with probability $1$, is not a Nash equilibrium. -/
example : ¬ IsBehavioralNash (bluffingGame 1 1)
    (Fin.cons (fun _ => PMF.pure true) (Fin.cons (fun _ => PMF.pure true) finZeroElim)) := by
  intro h
  have := ((isBehavioralNash_bluffingGame_iff one_pos one_pos _).1 h).2.1
  have e : ((PMF.pure true : PMF Bool) true).toReal = 1 := by simp
  erw [e] at this
  norm_num at this

/-- For a stake $a > 0$ and a bet $b > 0$, the second player expects $-ab/(2a + b)$ at the
equilibrium. -/
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution
      (Fin.cons (firstStrategy a b ha.le hb.le)
        (Fin.cons (secondStrategy a b ha.le hb.le) finZeroElim))) 1 = -(a * b / (2 * a + b)) := by
  rw [expectedPayoff_bluffingGame_one, (isBehavioralNash_bluffingGame ha hb).2]

end MathlibExtTest.GameTheory.BluffingGame
