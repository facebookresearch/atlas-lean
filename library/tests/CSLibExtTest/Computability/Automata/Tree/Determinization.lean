/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Tree.Determinization

/-! # Tests for determinization and Boolean closure of tree automata -/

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

private instance instFiniteSymbolL : Finite (Symbol L) := by
  let code : Symbol L → Fin 3 := fun s ↦ match s with
    | ⟨_, .a⟩ => 0
    | ⟨_, .b⟩ => 1
    | ⟨_, .fork⟩ => 2
  apply Finite.of_injective code
  rintro ⟨_, x⟩ ⟨_, y⟩ h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

private def a : L.Term Empty := .func Sym.a Fin.elim0
private def b : L.Term Empty := .func Sym.b Fin.elim0

private def free : BottomUpTreeAutomaton L Bool where
  final := {true}
  step _ _ _ := True

-- The nondeterministic automaton reaches both states on every term.
private theorem rootStates_free (t : L.Term Empty) : free.rootStates t = Set.univ := by
  induction t with
  | var x => exact x.elim
  | func f ts ih =>
    ext q
    rw [mem_rootStates_func]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun _ ↦ true, trivial, fun i ↦ by rw [ih i]; trivial⟩⟩

-- It is not deterministic, but its subset automaton is and reaches the one state `Set.univ`.
example : ¬ free.Deterministic := fun h ↦
  Bool.noConfusion (h Sym.a Fin.elim0 (q := true) (q' := false) trivial trivial)

example : free.subsetAutomaton.Deterministic := free.deterministic_subsetAutomaton

example : free.subsetAutomaton.rootStates a = {Set.univ} := by
  rw [rootStates_subsetAutomaton, rootStates_free]

-- Both accept every term.
example : free.subsetAutomaton.language = Set.univ := by
  rw [language_subsetAutomaton]
  refine Set.eq_univ_of_forall fun t ↦ (mem_language_iff_exists_mem_rootStates _ t).mpr
    ⟨true, rfl, ?_⟩
  rw [rootStates_free]
  trivial

-- Boolean combinations of one-element languages.
example : IsRecognizable (({a} ∪ {b})ᶜ : Set (L.Term Empty)) :=
  ((isRecognizable_singleton a).union (isRecognizable_singleton b)).compl

example : IsRecognizable (∅ : Set (L.Term Empty)) := by
  have h := (isRecognizable_singleton a).inter (isRecognizable_singleton a).compl
  rwa [Set.inter_compl_self] at h

-- A deterministic automaton for a union, with sets of states as states.
example : ∃ (S : Type) (_ : Finite S) (A : BottomUpTreeAutomaton L S)
    (D : BottomUpTreeAutomaton L (Set S)),
    A.language = {a} ∪ {b} ∧ D.Deterministic ∧ D.language = {a} ∪ {b} :=
  ((isRecognizable_singleton a).union (isRecognizable_singleton b)).exists_deterministic

end Cslib.Automata
