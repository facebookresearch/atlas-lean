/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GloveMarket
import Mathlib.Tactic

/-!
**Rank cutoffs, excess capacity and a fourth participant.**
In the order $0,1,2,3$ with holder zero and capacity two, player two adds a pair while
player three does not. With the same inventory the holder's average share among four
players is $5/4$. With just one supplier the two players split one unit equally.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 12.1, p. 215, poses the two-left-glove game;
these rank, small-market and excess-capacity checks are derived here. -/

namespace MathlibExtTest.GameTheory.GloveMarket

open MathlibExt.GameTheory.GloveMarket MathlibExt.GameTheory.ShapleyValue

private def inOrder : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)

example : marginalVector (market (0 : Fin 4) 2) inOrder 2 = 1 ∧
    marginalVector (market (0 : Fin 4) 2) inOrder 3 = 0 := by
  norm_num [marginal_in_order, inOrder, Fin.lt_def]

example : shapleyFormula (market (0 : Fin 4) 2) 0 = 5 / 4 ∧
    shapleyFormula (market (0 : Fin 4) 2) 1 = 1 / 4 := by
  rw [holder_share, supplier_share (0 : Fin 4) 1 (by decide)]; norm_num

example : shapleyFormula (market (0 : Fin 2) 2) = ![1 / 2, 1 / 2] := by
  funext i; fin_cases i
  · change shapleyFormula (market (0 : Fin 2) 2) 0 = 1 / 2
    rw [holder_share]; norm_num
  · change shapleyFormula (market (0 : Fin 2) 2) 1 = 1 / 2
    rw [supplier_share (0 : Fin 2) 1 (by decide)]; norm_num

example : shapleyFormula (market (0 : Fin 1) 2) 0 = 0 ∧
    shapleyFormula (market (0 : Fin 5) 0) 4 = 0 := by
  rw [holder_share, supplier_share (0 : Fin 5) 4 (by decide)]; norm_num

end MathlibExtTest.GameTheory.GloveMarket
