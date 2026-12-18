/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoStagePrivateState

/-!
**Checking the second decision.** These tests change a contingent reply while fixing the two
opening rules. They also check the equilibrium's opposing security bounds at reward $1$ and
the payoff when neither round carries a prize.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3.3, Example 6.3.4, pp. 127–128, for the positive
scoring cell and the unit-reward value; the contingent-plan checks are proved here. -/

namespace MathlibExtTest.GameTheory.TwoStagePrivateState

open MathlibExt.GameTheory.TwoStagePrivateState MathlibExt.GameTheory.LemkeHowsonWanted Convexity

-- The informed player opens truthfully, then opposes the previous column. The uninformed
-- player opens true. Copying versus opposing the first row changes the continuation score.
private def opposeColumn : RowPlan := (id, fun _ _ b => !b)

example (r : ℝ) : payoffMatrix r opposeColumn (true, fun a _ => a) = r ∧
    payoffMatrix r opposeColumn (true, fun a _ => !a) = r / 2 := by
  constructor <;> simp [payoffMatrix, hit, opposeColumn]; ring

-- Copying the row does not reveal the state within the opening round: if both openings
-- are fixed at false and both players copy those moves, only one state scores, twice.
example : payoffMatrix 5 (fun _ => false, fun _ _ b => b) (false, fun a _ => a) = 5 := by
  norm_num [payoffMatrix, hit]

example (x : StdSimplex ℝ RowPlan) (y : StdSimplex ℝ ColumnPlan) :
    bilinPayoff (payoffMatrix 1) x columnStrategy ≤ 3 / 4 ∧
      bilinPayoff (payoffMatrix 1) rowStrategy y = 3 / 4 := by
  simpa using And.intro (columnStrategy_caps (r := 1) (by norm_num) x) (rowStrategy_equalizes 1 y)

example (x : RowPlan) (y : ColumnPlan) : payoffMatrix 0 x y = 0 := by simp [payoffMatrix]

end MathlibExtTest.GameTheory.TwoStagePrivateState
