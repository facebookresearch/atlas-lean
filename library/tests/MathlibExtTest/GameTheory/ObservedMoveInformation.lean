/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ObservedMoveInformation
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
**Testing the timing of observation.** With bonuses $2$ and $8$, following the hidden bit gives
away enough information to reduce security from five to two. A second check varies the response
to an unsent row while leaving the response on the path of play unchanged.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for observed rows;
the bonus game and null-row tests are independent checks proved here. -/

namespace MathlibExtTest.GameTheory.ObservedMoveInformation

open MathlibExt.GameTheory MathlibExt.GameTheory.ObservedMoveInformation Finset Convexity

private noncomputable def fair : StdSimplex ℝ Bool :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num [Fintype.sum_bool])

example : security fair (matchingBonus 2 8) (fun s => StdSimplex.single s) = 2 ∧
    security fair (matchingBonus 2 8) (fun _ => StdSimplex.single false) = 5 := by
  obtain ⟨_, h₁, h₂, _⟩ := revealing_match_lt_pooling fair (fun _ => by simp [fair])
    (d := 2) (k := 8) (by norm_num) (by norm_num)
  exact ⟨h₁, h₂.trans (by norm_num)⟩

-- Once the false row is always played, even arbitrary changes at true have no payoff effect.
example {S J : Type*} [Fintype S] [Fintype J] (p : StdSimplex ℝ S) (A : S → Bool → J → ℝ)
    (y z : Bool → StdSimplex ℝ J) (h : y false = z false) :
    payoff p A (fun _ => StdSimplex.single false) y =
      payoff p A (fun _ => StdSimplex.single false) z := by
  simp [payoff, columnContribution, matrixGame, SignalingGame.reach,
    StdSimplex.weights_single, Finsupp.single_apply, h]

-- An informed sender can ignore its information and guarantee the whole uninformed optimum,
-- simultaneously against all mixed column policies (not just against constant columns).
example {S I J : Type*} [Fintype S] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (p : StdSimplex ℝ S) (A : S → I → J → ℝ) : ∃ q : StdSimplex ℝ I, ∀ y,
    (univ.sup' univ_nonempty fun i => univ.inf' univ_nonempty fun j => ∑ s, p.weights s * A s i j) ≤
      payoff p A (fun _ => q) y := by
  obtain ⟨q, hq⟩ := (isGreatest_pooling_security p A).1
  refine ⟨q, fun y => ?_⟩
  exact hq ▸ (isLeast_security p A (fun _ => q)).2 (Set.mem_range_self y)

end MathlibExtTest.GameTheory.ObservedMoveInformation
