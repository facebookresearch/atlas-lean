/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ParsingExpressionLanguageClosure

/-!
# Tests of parsing expression language closure

The same nonterminal name may have different rules in the two grammars. A looping left
alternative blocks a choice, unlike a complete one. The three-letter grammar accepts the
empty input and `aabbcc` but rejects both `a` and a trailing `c` after `abc`.
-/

namespace CSLibExtTest.ComputerScience.ParsingExpressionLanguageClosure

open Cslib.PEG
open scoped Cslib.PEG

private def emptyMatch : Grammar Bool where
  NT := Unit
  rules := fun _ => .epsilon
  start := .epsilon

private def loop : Grammar Bool := .selfLoop

example : loop.sumRules emptyMatch (.inl ()) = .nonterminal (.inl ()) := rfl

example : loop.sumRules emptyMatch (.inr ()) = .epsilon := rfl

example : (loop.sum emptyMatch
    (.choice (loop.start.mapNonterminal .inl) (emptyMatch.start.mapNonterminal .inr))).language =
      ⊥ :=
  (Grammar.closureProperties.2 emptyMatch rfl).2.2.2.2

example : (emptyMatch.sum loop
    (.choice (emptyMatch.start.mapNonterminal .inl) (loop.start.mapNonterminal .inr))).language =
      ⊤ := by
  have h : emptyMatch.Complete := Grammar.complete_iff.mpr fun x => ⟨_, _, .epsilon x⟩
  rw [((Grammar.closureProperties.1 emptyMatch loop).2 h).1,
    (Grammar.closureProperties.2 emptyMatch rfl).2.1, top_sup_eq]

example : [] ∈ anbncnGrammar.language := by
  rw [anbncnGrammar_language.2.2.1]
  exact ⟨0, rfl⟩

example : [0, 0, 1, 1, 2, 2] ∈ anbncnGrammar.language := by
  rw [anbncnGrammar_language.2.2.1]
  exact ⟨2, rfl⟩

example : [0] ∉ anbncnGrammar.language := by
  rw [anbncnGrammar_language.2.2.1]
  rintro ⟨n, h⟩
  have := congrArg List.length h
  simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate] at this
  omega

example : ¬ Matches anbncnRules
    (.seq (.star (.terminal 0)) (.seq (.nonterminal 1) (.not (Expr.terminalChoice [0, 1, 2]))))
    [0, 1, 2, 2] := by
  exact fun h => absurd ((anbncnGrammar_language.2.1 1 [2, 2] (by decide) (by decide)).mp h)
    (by decide)

end CSLibExtTest.ComputerScience.ParsingExpressionLanguageClosure
