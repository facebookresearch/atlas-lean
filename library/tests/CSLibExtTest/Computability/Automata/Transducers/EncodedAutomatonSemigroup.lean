/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.EncodedAutomatonSemigroup

/-! # Tests for the uniform word problem -/

namespace Cslib.Automata.AutomatonSemigroupWanted

-- The table is read row by row, reducing both coordinates and filling missing entries.
example : (decodeTable 1 3 [(0, 0), (1, 0), (0, 1), (5, 8)]).step 1 0 = some (1, 2) := rfl

example : (decodeTable 1 3 [(1, 2)]).step 1 0 = some (0, 0) := rfl

-- The state indices 5 and 1 denote the same state.
example : WordProblem (1, 2, [(0, 0), (1, 0), (0, 1), (1, 1)], (5, []), (1, [])) := rfl

-- This machine emits the previous state and stores the input. The two products have the
-- same first output on every letter, but their residual actions differ.
example : ¬ WordProblem (1, 2, [(0, 0), (1, 0), (0, 1), (1, 1)], (0, [1]), (0, [0])) := by
  intro h
  have hw := congrFun h (some [0, 0])
  change (some [0, 1] : Option (List (Fin 2))) = some [0, 0] at hw
  exact (by decide : (some [0, 1] : Option (List (Fin 2))) ≠ some [0, 0]) hw

-- When the alphabet is empty, even products of different lengths agree.
example : WordProblem (1, 0, [], (0, [1]), (1, [])) := by
  unfold WordProblem
  funext w
  match w with
  | none => rfl
  | some [] => rfl
  | some (a :: _) => exact nomatch a

example : ComputablePred WordProblem := primrecPred_wordProblem.computablePred

example (T : SynchronousAutomaton Bool Bool) (q r : Bool) :
    IsWordAction (T.stateAction q * T.stateAction r) := by
  apply (automaton_semigroups_and_monoids.{0, 0, 0} T).2.2.1
  have hs := (T.generatedMonoid_le_iff _).mp le_rfl
  exact T.generatedMonoid.mul_mem (hs q) (hs r)

end Cslib.Automata.AutomatonSemigroupWanted
