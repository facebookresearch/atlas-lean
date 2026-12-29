/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.KuhnPoker
import Mathlib.Tactic

/-! # Tests for Kuhn poker

The examples give some probabilities of the strategies, the two ends `α = 0` and `α = 1/3` of the
family, the payoff `1/18` of the second player at an equilibrium, the bound `-1/18` for a first
player who bets or calls at every information set against the second player's strategy, and the
guarantee of the second player against every strategy of the first. Every hypothesis is proved. -/

open MathlibExt.GameTheory MathlibExt.GameTheory.KuhnPoker
open MathlibExt.GameTheory.ExtensiveFormGame (IsBehavioralNash)

namespace MathlibExtTest.GameTheory.KuhnPoker

/-- With `α = 1/3` the first player bets with `K` with probability `1`. -/
example : firstStrategy (1 / 3) (by norm_num) le_rfl (2, false) true = 1 := by
  simp [firstStrategy, PMF.ofFintype_apply]

/-- With `α = 0` the first player never bets with `J`. -/
example : firstStrategy 0 le_rfl (by norm_num) (0, false) true = 0 := by
  simp [firstStrategy, PMF.ofFintype_apply]

/-- The second player calls a bet with `Q` with probability `1/3` and folds with probability
`2/3`. -/
example : secondStrategy (1, true) true = ENNReal.ofReal (1 / 3) ∧
    secondStrategy (1, true) false = ENNReal.ofReal (2 / 3) := by
  refine ⟨by simp [secondStrategy, PMF.ofFintype_apply], ?_⟩
  simp [secondStrategy, PMF.ofFintype_apply]
  norm_num

/-- The two ends of the family give equilibria with payoff `-1/18` for the first player. -/
example : IsBehavioralNash kuhnPoker ![firstStrategy 0 le_rfl (by norm_num), secondStrategy] ∧
    IsBehavioralNash kuhnPoker
      ![firstStrategy (1 / 3) (by norm_num) le_rfl, secondStrategy] :=
  ⟨(isBehavioralNash_kuhnPoker _ _).1, (isBehavioralNash_kuhnPoker _ _).1⟩

/-- At an equilibrium the second player expects to win `1/18`. -/
example : kuhnPoker.expectedPayoff
    (kuhnPoker.behaviorDistribution ![firstStrategy (1 / 6) (by norm_num) (by norm_num),
      secondStrategy]) 1 = 1 / 18 := by
  rw [expectedPayoff_kuhnPoker_one, (isBehavioralNash_kuhnPoker _ _).2]
  norm_num

/-- A first player who bets or calls at every information set gets at most `-1/18` against the
second player's strategy. -/
example : kuhnPoker.expectedPayoff
    (kuhnPoker.behaviorDistribution ![fun _ => PMF.pure true, secondStrategy]) 0 ≤ -1 / 18 :=
  (kuhnPoker_guarantees (α := 0) le_rfl (by norm_num)).2 _

/-- The second player's strategy guarantees it at least `1/18` against every behavior strategy of
the first player. -/
example (β : Fin 3 × Bool → PMF Bool) :
    1 / 18 ≤ kuhnPoker.expectedPayoff (kuhnPoker.behaviorDistribution ![β, secondStrategy]) 1 := by
  rw [expectedPayoff_kuhnPoker_one]
  linarith [(kuhnPoker_guarantees (α := 0) le_rfl (by norm_num)).2 β]

end MathlibExtTest.GameTheory.KuhnPoker
