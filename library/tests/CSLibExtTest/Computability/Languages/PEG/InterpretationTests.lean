/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.PEG.Interpretation

/-! # Tests for the interpretation of a parsing expression grammar as a function -/

namespace Cslib.PEG

-- A grammar over `Fin 2` with one nonterminal, whose rule is `ε`, and the start expression `ε*`.
private def loopGrammar : Grammar (Fin 2) where
  NT := Unit
  rules := fun _ => .epsilon
  start := .star .epsilon

-- A matching terminal consumes a prefix of the input.
example : ∃ z, [0, 1] = [(0 : Fin 2)] ++ z :=
  loopGrammar.interpretation_is_function.1 (.terminal 0) [0, 1] 1 [0]
    (Evaluates.terminalSuccess 0 [1])

-- The nonterminal evaluates its rule `ε` in two steps, and that is its only outcome.
example (n : Nat) (o : Option (List (Fin 2)))
    (h : Evaluates loopGrammar.rules (.nonterminal ()) [0, 1] n o) : n = 2 ∧ o = some [] :=
  loopGrammar.interpretation_is_function.2.1 _ _ _ _ _ _ h
    (Evaluates.nonterminal (Evaluates.epsilon [0, 1]))

-- On `[1]`, the choice `0 / 1` fails on the left and then succeeds on the right, in three steps;
-- that is its only outcome.
example (n : Nat) (o : Option (List (Fin 2)))
    (h : Evaluates loopGrammar.rules (.choice (.terminal 0) (.terminal 1)) [1] n o) :
    n = 3 ∧ o = some [1] :=
  loopGrammar.interpretation_is_function.2.1 _ _ _ _ _ _ h
    (Evaluates.choiceRight (Evaluates.terminalFailure (by decide))
      (Evaluates.terminalSuccess 1 []))

-- `ε` succeeds on every input without consuming any of it, so the start expression `ε*` has no
-- outcome on any input: the grammar is not complete.
example (x : List (Fin 2)) (n : Nat) (o : Option (List (Fin 2))) :
    ¬ Evaluates loopGrammar.rules loopGrammar.start x n o :=
  loopGrammar.interpretation_is_function.2.2 .epsilon x 1 (Evaluates.epsilon x) n o

example : ¬ loopGrammar.Complete := fun h => by
  obtain ⟨n, o, ho⟩ := Grammar.complete_iff.mp h []
  exact loopGrammar.interpretation_is_function.2.2 .epsilon [] 1 (Evaluates.epsilon []) n o ho

end Cslib.PEG
