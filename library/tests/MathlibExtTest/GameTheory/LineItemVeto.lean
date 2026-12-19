/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LineItemVeto

/-!
**A vetoed bill is not an enacted bill.** For the example's rank payoffs plus one, every pure
subgame-perfect comparison lowers executive utility from $3$ to $2$. The two item-veto openings
are both possible. An incorrect response at an unvisited joint proposal fails subgame perfection
even with the same realized payoff.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.1, Example 6.1.3 and Figure 6.2, pp. 115–117, for the
payoffs and menus; the checks of both openings and the off-path deviation are proved here. -/

namespace MathlibExtTest.GameTheory.LineItemVeto

open MathlibExt.GameTheory MathlibExt.GameTheory.LineItemVeto PerfectInfoGame

private def payoff (b : Fin 4) (i : Bool) : ℝ := (rank i b : ℝ) + 1

private theorem order_ok : RespectsRanks payoff := by
  intro i a b
  simp [payoff]

example : (plan payoff false 3 (executiveReply false)).IsSubgamePerfect ∧
    (plan payoff true 0 (executiveReply true)).IsSubgamePerfect ∧
    (plan payoff true 1 (executiveReply true)).IsSubgamePerfect := by
  exact ⟨(subgamePerfect_iff _ order_ok _ _).mpr ⟨3, rfl, rfl⟩,
    (subgamePerfect_iff _ order_ok _ _).mpr ⟨0, Or.inl rfl, rfl⟩,
    (subgamePerfect_iff _ order_ok _ _).mpr ⟨1, Or.inr rfl, rfl⟩⟩

example (p : Profile (tree payoff false)) (q : Profile (tree payoff true))
    (hp : p.IsSubgamePerfect) (hq : q.IsSubgamePerfect) : p.outcome true = 3 ∧ q.outcome true = 2 := by
  obtain ⟨ha, hb, _⟩ := line_item_veto_lowers_payoff payoff order_ok p q hp hq
  rw [ha, hb]; norm_num [payoff, rank]

-- On the equilibrium empty opening this schedule enacts nothing; its noncredible promise
-- is to keep the whole package rather than just the jobs item when both are offered.
private def keepBoth (b : Fin 4) : Fin (menuExtra true b + 1) :=
  if b = 3 then 3 else executiveReply true b

example : (plan payoff true 0 keepBoth).outcome = payoff 0 ∧
    ¬ (plan payoff true 0 keepBoth).IsSubgamePerfect := by
  refine ⟨rfl, fun h => ?_⟩
  cases (Profile.isSubgamePerfect_iff_isBackwardInduction _).mp h with
  | node _ sub =>
    cases sub 3 with
    | node opt _ =>
      have bad : payoff 2 true ≤ payoff 3 true := opt 2
      norm_num [payoff, rank] at bad

end MathlibExtTest.GameTheory.LineItemVeto
