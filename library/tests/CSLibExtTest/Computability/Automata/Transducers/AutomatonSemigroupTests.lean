/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.AutomatonSemigroup
meta import CSLibExt.Computability.Automata.Transducers.AutomatonWordProblem
meta import Mathlib.Data.Fintype.Defs

/-! # Tests for automaton semigroups and monoids -/

namespace Cslib.Automata

private def partialTable : SynchronousAutomaton Unit Bool where
  step _ a := if a then none else some ((), true)

private def shift : SynchronousAutomaton Bool Bool where
  step q a := some (a, q)

private def shiftMealy : MealyMachine Bool Bool Bool where
  step q a := (a, q)
  start := true

private def noLetters : SynchronousAutomaton Unit Empty where
  step _ a := nomatch a

example : partialTable.runOut () [] = some [] := by
  rw [SynchronousAutomaton.runOut_nil]

example : partialTable.runOut () [false, false] = some [true, true] := by
  simp [SynchronousAutomaton.runOut_cons, partialTable]

example : partialTable.runOut () [true] = none := by
  simp [SynchronousAutomaton.runOut_cons, partialTable]

-- The first step succeeds, but failure in the tail makes the whole output undefined.
example : partialTable.runOut () [false, true] = none := by
  simp [SynchronousAutomaton.runOut_cons, partialTable]

example : ¬ partialTable.transition.Complete := by
  rw [partialTable.complete_iff]
  exact fun h => h () true rfl

private theorem shift_complete : shift.transition.Complete := by
  rw [shift.complete_iff]
  intro q a
  exact Option.some_ne_none _

example : noLetters.transition.Complete ∧ noLetters.runOut () [] = some [] := by
  exact ⟨noLetters.complete_iff.mpr (fun _ a => nomatch a), noLetters.runOut_nil _⟩

-- The output is the starting state followed by all but the last input letter.
example : shift.runOut false [true, false, true] = some [false, true, false] := by
  simp [SynchronousAutomaton.runOut_cons, shift]

example : shift.runOut true [true, false, true] = some [true, true, false] := by
  simp [SynchronousAutomaton.runOut_cons, shift]

-- Use the existing Mealy interface: a `true` start does not change a run started at `false`.
example : shift.runOut false [true, false, true] = some (shiftMealy.runOut false [true, false, true]) :=
  shift.runOut_eq_some_mealy shiftMealy (fun _ _ => rfl) _ _

example : some ((shift.toMealy shift_complete false).step true false) = some (false, true) :=
  shift.toMealy_step shift_complete false true false

example : ∃ y, shift.runOut false [true] = some y ∧ y <+: [false, true, false] := by
  exact ⟨[false], by simp [SynchronousAutomaton.runOut_cons, shift], ⟨[true, false], rfl⟩⟩

example : (shift.runOut true [true, false, true]).map List.length = some 3 := by
  simp [SynchronousAutomaton.runOut_cons, shift]

-- The inverse swaps letters, but does not reverse the edge from false to true.
example : shift.transition.inverse false false true true := by
  rw [SynchronousTransition.inverse_apply_iff, shift.transition_iff]
  rfl

example : ¬ shift.transition.Reversible := by
  rw [SynchronousTransition.reversible_iff]
  intro h
  have h₁ := (shift.transition_iff false false false false).mpr rfl
  have h₂ := (shift.transition_iff true false true false).mpr rfl
  exact Bool.false_ne_true (h false true false false true false h₁ h₂).1

example : ¬ shift.transition.InverseDeterministic := by
  rw [SynchronousTransition.inverseDeterministic_iff]
  intro h
  have h₁ := (shift.transition_iff false false false false).mpr rfl
  have h₂ := (shift.transition_iff false true false true).mpr rfl
  exact Bool.false_ne_true (h false false true false false true h₁ h₂).1

example : partialTable.transition.BiDeterministic := by
  refine (SynchronousTransition.biDeterministic_iff _).mpr ⟨partialTable.deterministic, ?_⟩
  rw [SynchronousTransition.inverseDeterministic_iff]
  rintro ⟨⟩ a a' b ⟨⟩ ⟨⟩ ha ha'
  cases a <;> cases a' <;>
    simp_all [SynchronousAutomaton.transition_iff, partialTable]

-- Two outgoing transitions on one input, but there is at most one incoming transition for
-- each fixed input and target, or each fixed output and target.
private def branching (q a b p : Bool) : Prop :=
  q = false ∧ a = false ∧ b = p

example : ¬ SynchronousTransition.Deterministic branching := by
  rw [SynchronousAutomaton.deterministic_iff_exists_table]
  rintro ⟨U, hU⟩
  have h₁ := (U.transition_iff false false false false).mp
    (hU ▸ (show branching false false false false from ⟨rfl, rfl, rfl⟩))
  have h₂ := (U.transition_iff false false true true).mp
    (hU ▸ (show branching false false true true from ⟨rfl, rfl, rfl⟩))
  exact Bool.false_ne_true (congrArg Prod.fst (Option.some.inj (h₁.symm.trans h₂)))

example : SynchronousTransition.BiReversible branching := by
  rw [SynchronousTransition.biReversible_iff, SynchronousTransition.reversible_iff,
    SynchronousTransition.reversible_iff]
  constructor
  · rintro q q' a b b' p ⟨rfl, _, rfl⟩ ⟨rfl, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro q q' a b b' p
    rw [SynchronousTransition.inverse_apply_iff, SynchronousTransition.inverse_apply_iff]
    rintro ⟨rfl, rfl, _⟩ ⟨rfl, rfl, _⟩
    exact ⟨rfl, rfl⟩

example : partialTable.stateAction () none = none :=
  partialTable.stateAction_apply () none

-- Reversing the multiplication order would give [true, false].
private theorem shift_product : (shift.stateAction false * shift.stateAction true)
    (some [true, true]) = some [false, true] := by
  change shift.stateAction false (shift.stateAction true (some [true, true])) = _
  simp [SynchronousAutomaton.stateAction_apply, SynchronousAutomaton.runOut_cons, shift]

example : @decide (([false, true].map shift.stateAction).prod =
    ([true, false].map shift.stateAction).prod)
    (shift.decideWordProblem [false, true] [true, false]) = false := by
  refine @decide_eq_false _ (shift.decideWordProblem [false, true] [true, false]) ?_
  intro h
  have hw := congrFun h (some [true, true])
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hw
  rw [shift_product] at hw
  change some [false, true] = shift.stateAction true (shift.stateAction false (some [true, true]))
    at hw
  simp [SynchronousAutomaton.stateAction_apply, SynchronousAutomaton.runOut_cons, shift] at hw

example : partialTable.stateAction () ∈ partialTable.generatedSemigroup :=
  (partialTable.generatedSemigroup_le_iff _).mp le_rfl ()

-- Every nonempty product fails on [true]; the identity does not.
example : 1 ∉ partialTable.generatedSemigroup := by
  let effects : Subsemigroup (Function.End (Option (List Bool))) :=
    { carrier := {f | f none = none ∧ f (some [true]) = none}
      mul_mem' := by
        intro f g hf hg
        change (f none = none ∧ f (some [true]) = none) at hf
        change (g none = none ∧ g (some [true]) = none) at hg
        change f (g none) = none ∧ f (g (some [true])) = none
        simp only [hg.1, hg.2, hf.1, and_self] }
  have h : partialTable.generatedSemigroup ≤ effects :=
    (partialTable.generatedSemigroup_le_iff effects).mpr fun q => by
      change partialTable.stateAction q none = none ∧
        partialTable.stateAction q (some [true]) = none
      simp [SynchronousAutomaton.stateAction_apply, SynchronousAutomaton.runOut_cons,
        partialTable]
  exact fun h₁ => Option.some_ne_none [true] (h h₁).2

example : 1 ∈ partialTable.generatedMonoid := partialTable.generatedMonoid.one_mem

-- The monoid does not contain arbitrary endomorphisms: all its elements fix the empty word.
example : (fun _ => none : Function.End (Option (List Bool))) ∉ partialTable.generatedMonoid := by
  let effects : Submonoid (Function.End (Option (List Bool))) :=
    { carrier := {f | f (some []) = some []}
      one_mem' := rfl
      mul_mem' := by
        intro f g hf hg
        change f (some []) = some [] at hf
        change g (some []) = some [] at hg
        change f (g (some [])) = some []
        rw [hg, hf] }
  have h : partialTable.generatedMonoid ≤ effects :=
    (partialTable.generatedMonoid_le_iff effects).mpr fun q => by
      change partialTable.stateAction q (some []) = some []
      simp [SynchronousAutomaton.stateAction_apply]
  exact fun hn => Option.some_ne_none ([] : List Bool) (h hn).symm

-- Clients can certify both variants using the table's transition predicate, not a start state.
example : IsAutomatonAlgebra partialTable.generatedSemigroup false false :=
  (isAutomatonAlgebra_iff _ _ _).mpr
    ⟨Unit, Bool, inferInstance, inferInstance, inferInstance, partialTable,
      fun h => Bool.noConfusion h, ⟨MulEquiv.refl _⟩⟩

example : IsAutomatonAlgebra shift.generatedMonoid true true :=
  (isAutomatonAlgebra_iff _ _ _).mpr
    ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, shift,
      fun _ => shift_complete, ⟨MulEquiv.refl _⟩⟩

-- Hand-computed inequality: [true] is outside the domain of the one-state product but inside
-- the domain of the empty product. Exercise the decision API without unfolding its definition.
example : @decide (([()].map partialTable.stateAction).prod =
    (([] : List Unit).map partialTable.stateAction).prod)
    (partialTable.decideWordProblem [()] []) = false := by
  refine @decide_eq_false _ (partialTable.decideWordProblem [()] []) ?_
  intro h
  have hw := congrFun h (some [true])
  change partialTable.stateAction () (some [true]) = some [true] at hw
  simp [SynchronousAutomaton.stateAction_apply, SynchronousAutomaton.runOut_cons, partialTable] at hw

-- Distinct state lists over an empty alphabet act alike: they both fix the sole word.
example : @decide (([()].map noLetters.stateAction).prod =
    (([] : List Unit).map noLetters.stateAction).prod)
    (noLetters.decideWordProblem [()] []) = true := by
  refine @decide_eq_true _ (noLetters.decideWordProblem [()] []) ?_
  funext w
  cases w with
  | none => exact noLetters.stateAction_apply () none
  | some w =>
    cases w with
    | nil =>
      change noLetters.stateAction () (some []) = some []
      simp [SynchronousAutomaton.stateAction_apply]
    | cons a _ => exact nomatch a

-- Run the public solver as well as checking the expected answers independently above.

/-- info: false -/
#guard_msgs in
#eval @decide _ (shift.decideWordProblem [false, true] [true, false])

/-- info: false -/
#guard_msgs in
#eval @decide _ (partialTable.decideWordProblem [()] [])

/-- info: true -/
#guard_msgs in
#eval @decide _ (noLetters.decideWordProblem [()] [])

end Cslib.Automata
