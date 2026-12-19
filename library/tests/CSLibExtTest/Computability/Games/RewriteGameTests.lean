/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.RewriteGame

open Cslib.Decidability.Rewriting
open MetaMathlibExt.SpragueGrundy

private def rules : List (Rule Bool) := [([true], [])]

private theorem rulesShorten : RewriteGame.LengthDecreasing rules := by
  intro r hr
  change r ∈ [([true], [])] at hr
  rcases List.mem_singleton.mp hr with rfl
  decide

private def game : RewriteGame Bool := RewriteGame.ofLengthDecreasing rules rulesShorten

-- Either occurrence can be rewritten, without disturbing the rest of the word.
example : game.moves [true, false, true] = { [false, true], [true, false] } := by decide

-- Rewriting two distinct occurrences can lead to the same successor.
example : game.moves [true, true] = { [true] } := by decide

-- The rule does not match a `false` letter or the empty word.
example : game.moves [false] = ∅ := by decide
example : game.moves [] = ∅ := by decide

private theorem falseFinal : game.IsFinal [false] := by
  intro next step
  have hm := (game.mem_moves_iff [false] next).2 step
  have h : game.moves [false] = ∅ := by decide
  simp [h] at hm

example : game.IsP [false] := RewriteGame.isP_of_isFinal falseFinal

private theorem gameShortens : game.StronglyTerminating := rulesShorten

example : game.IsN [true, false] := by
  intro hp
  have hm : [false] ∈ game.moves [true, false] := by decide
  exact ((game.isP_iff [true, false]).1 hp) [false]
    ((game.mem_moves_iff [true, false] [false]).1 hm) (RewriteGame.isP_of_isFinal falseFinal)

example : IsP (game.toImpartialGame gameShortens [true, false]) [false] :=
  (game.isP_toImpartialGame_iff gameShortens [true, false] [false]).1
    (RewriteGame.isP_of_isFinal falseFinal)

example : (game.toImpartialGame gameShortens [true, false]).rank [true, false, true] = 3 := rfl

-- Example 1 of Duchêne et al.: octal game 0.37, with `true` for a and `false` for b.
private def octalRules : List (Rule Bool) :=
  [([true], []), ([true, true], []), ([true, true], [false])]

private theorem octalRulesShorten : RewriteGame.LengthDecreasing octalRules := by
  intro r hr
  simp [octalRules] at hr
  rcases hr with rfl | rfl | rfl <;> decide

example : (RewriteGame.ofLengthDecreasing octalRules octalRulesShorten).moves
    [false, true, true, false] = { [false, true, false], [false, false], [false, false, false] } :=
  by decide
