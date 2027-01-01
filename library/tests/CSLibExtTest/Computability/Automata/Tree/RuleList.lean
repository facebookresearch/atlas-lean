/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Tree.RuleList

/-! # Tests for the words of tree automata and ground terms -/

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)
open BottomUpTreeAutomaton

private inductive Sym : ℕ → Type where
  | a : Sym 0
  | b : Sym 0
  | fork : Sym 2

private abbrev L : Language where
  Functions := Sym
  Relations := fun _ ↦ Empty

private def numbering : Symbol L ≃ Fin 3 where
  toFun
    | ⟨_, .a⟩ => 0
    | ⟨_, .b⟩ => 1
    | ⟨_, .fork⟩ => 2
  invFun
    | 0 => ⟨_, .a⟩
    | 1 => ⟨_, .b⟩
    | 2 => ⟨_, .fork⟩
  left_inv s := by rcases s with ⟨_, s⟩; cases s <;> rfl
  right_inv i := match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

private instance instFiniteSymbolL : Finite (Symbol L) := Finite.of_equiv _ numbering.symm

private def a : L.Term Empty := .func Sym.a Fin.elim0
private def b : L.Term Empty := .func Sym.b Fin.elim0
private def fork (l r : L.Term Empty) : L.Term Empty := .func Sym.fork ![l, r]

-- Prefix notation: each occurrence is the number of the symbol and its arity.
example : termWords numbering (fork a (fork b a)) = [2, 2, 0, 0, 2, 2, 1, 0, 0, 0] := rfl

-- The rules `a → 0`, `b → 1` and `fork(0, 1) → 1` with final state `1`.
private def rules : List (TransitionRule L (Fin 2)) :=
  [⟨0, Sym.a, Fin.elim0, 0⟩, ⟨0, Sym.b, Fin.elim0, 1⟩, ⟨2, Sym.fork, ![0, 1], 1⟩]

example : automatonWords numbering [1] rules =
    [3, 2, 1, 1, 3, 0, 0, 0, 1, 0, 1, 2, 2, 1, 0, 1] := rfl

example : ruleOffset rules 2 = 6 := rfl

example : ruleWord numbering rules 2 4 = 1 := rfl

-- The automaton given by the lists has exactly the listed transitions.
example : (ofRules [1] rules).step Sym.fork ![0, 1] 1 := by
  change _ ∈ rules
  simp [rules]

example : ¬ (ofRules [1] rules).step Sym.a Fin.elim0 1 := by
  change _ ∉ rules
  simp [rules]

-- Every automaton arises from lists.
example (A : BottomUpTreeAutomaton L Bool) : ∃ finals rules, ofRules finals rules = A :=
  exists_ofRules_eq A

end Cslib.Automata
