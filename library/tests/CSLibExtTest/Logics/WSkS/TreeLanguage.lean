/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.WSkS.TreeLanguage
import Mathlib.Data.Fin.VecNotation
import Batteries.Tactic.Lint

/-! # Tests for WSkS on finite ranked trees -/

namespace Cslib.Logic.WSkS

open FirstOrder
open Cslib.Automata
open Cslib.Unification.FirstOrderTerms (Symbol)

variable {L : Language} {k m : ℕ} (bound : ∀ {r}, L.Functions r → r ≤ k)
    (symbols : Fin m ≃ Symbol L)

-- A leaf has just its root as a position, independently of the size of the ambient tree.
example (a : L.Functions 0) : treeCode bound symbols (.func a Fin.elim0) 0 = {[]} := by
  classical
  simp [treeCode, positionsWhere]

-- The two leaf occurrences at distinct children must not collapse into one address.
example (bd : ∀ {r}, L.Functions r → r ≤ 2) (f : L.Functions 2) (a : L.Functions 0) :
    positionsWhere bd (fun s => s.1 = 0) (.func f (fun _ => .func a Fin.elim0)) =
      {[0], [1]} := by
  classical
  ext w
  simp [positionsWhere, Finset.mem_biUnion, Fin.exists_fin_two, eq_comm]

-- Realization on a finite code does not relativize node quantification to its support:
-- the immediate successor of the root is outside the code of any nullary term.
example (a : L.Functions 0) (i : Fin k) :
    (.func a Fin.elim0 : L.Term Empty) ∈
      (Formula.exNode (.neg (.mem (.var 0) 0)) : Formula k 0 (m + 1)).rankedTreeLanguage
        bound symbols := by
  refine ⟨[i], ?_⟩
  simp [Formula.Realize, Term.eval, treeCode, positionsWhere]

-- Substituting the automaton witness certifies regularity, rather than just comparing
-- two presentations of satisfaction.
example [Finite (Symbol L)] (j : Fin m) : BottomUpTreeAutomaton.IsRecognizable
    ((Formula.emptySet j.succ).rankedTreeLanguage bound symbols) := by
  rw [emptySet_rankedTreeLanguage]
  exact BottomUpTreeAutomaton.isRecognizable_language _

end Cslib.Logic.WSkS

#lint only unusedArguments in CSLibExt.Logics.WSkS.TreeLanguage

#print axioms Cslib.Logic.WSkS.positionsWhere_func_eq_empty
#print axioms Cslib.Logic.WSkS.emptySet_rankedTreeLanguage
