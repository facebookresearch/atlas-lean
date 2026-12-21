/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.PerfectHatStrategy

open HatGuess Finset

private def C : Finset (Hats 3) := {fun _ ↦ false, fun _ ↦ true}
private def S := codeStrategy C

-- On 011 the first player sees two ones and guesses zero; the others see different colors
-- and abstain. Flipping the unseen bit gives 111: the first player still guesses zero.
example : let x : Hats 3 := ![false, true, true]
    S 0 (fun j ↦ x j) = some false ∧ S 1 (fun j ↦ x j) = none ∧ S 2 (fun j ↦ x j) = none ∧
      Wins S x ∧ ¬ Wins S (flip x 0) := by decide

-- Six of eight assignments win, and the two monochromatic words lose, with fair mass 1/4.
example : (univ.filter (Wins S)).card = 6 ∧ winProb S = 3 / 4 :=
  ⟨by decide, three_player_sharp.2⟩

-- No wrong answer is not sufficient: silence loses even on a nonconstant assignment.
example : ¬ Wins (fun _ _ ↦ none : Strategy 2) ![true, false] := by decide

-- A loop can never make a positive-in-degree sink. Including both directions on the
-- one-dimensional cube edge likewise gives no sink at either endpoint.
example : (univ.filter (Sink (fun _ j ↦ j.isNone : Graph 1))).card = 0 ∧
    (univ.filter (Sink (fun _ j ↦ j.isSome : Graph 1))).card = 0 := by decide
