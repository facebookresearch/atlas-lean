/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.AutomataTraceInclusion
import Mathlib.Data.Seq.Basic

/-!
# Tests for moves and finite traces through fragments

A four-state automaton advances along two visible steps separated by a silent step.
The tests apply both equivalences in both directions, including a fragment that begins
outside the start set and a silent move with an empty visible word. They reject an incorrect
endpoint and a finite trace that omits the first visible action.

Source: N. Lynch and F. Vaandrager, "Forward and backward simulations, Part I: Untimed systems",
Information and Computation 121(2):214–233, 1995, Section 2.1 of the author version dated
October 31, 1994, https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf.
-/

namespace CSLibExtTest.ComputerScience.AutomataTraceInclusion

open Cslib.LTS Cslib.LTS.UntimedAutomaton
open Stream' (Seq)

private def chain : UntimedAutomaton (Fin 4) ℕ where
  Tr s a t := t.val = s.val + 1 ∧ a = if s = 1 then none else some (s.val + 1)
  start := {0}
  start_nonempty := ⟨0, rfl⟩

private def fragment : Fragment (Fin 4) ℕ :=
  ⟨0, Seq.ofList [(some 1, 1), (none, 2), (some 3, 3)]⟩

private theorem fragment_valid : chain.IsFragment fragment := by
  rintro (_ | _ | _ | i) s t a hs hstep
  all_goals simp only [Fragment.states, fragment, Seq.ofList_cons, Seq.ofList_nil,
    Seq.map_cons, Seq.map_nil, Seq.get?_cons_zero, Seq.get?_cons_succ, Seq.get?_nil,
    Option.some.injEq, Prod.mk.injEq, Nat.reduceAdd, zero_add, reduceCtorEq] at hs hstep
  all_goals rcases hstep with ⟨rfl, rfl⟩
  all_goals subst s
  all_goals simp [chain]

private theorem chain_move : chain.Move 0 [1, 3] 3 := by
  apply (move_and_finiteTraces_iff_fragment chain).1 0 3 [1, 3] |>.mpr
  exact ⟨fragment, [some 1, none, some 3], fragment_valid, rfl, ⟨3, rfl, rfl⟩,
    by simp [fragment, Fragment.actions, Seq.ofList_cons], rfl⟩

example : ∃ (f : Fragment (Fin 4) ℕ) (labels : List (Option ℕ)),
    chain.IsFragment f ∧ f.first = 0 ∧ f.EndsAt 3 ∧
      f.actions = Seq.ofList labels ∧ labels.reduceOption = [1, 3] :=
  ((move_and_finiteTraces_iff_fragment chain).1 0 3 [1, 3]).mp chain_move

private theorem chain_trace : [1, 3] ∈ chain.finiteTraces := by
  apply (move_and_finiteTraces_iff_fragment chain).2 [1, 3] |>.mpr
  exact ⟨fragment, [some 1, none, some 3], fragment_valid, rfl,
    by simp [fragment, Fragment.actions, Seq.ofList_cons], rfl⟩

example : ∃ (f : Fragment (Fin 4) ℕ) (labels : List (Option ℕ)),
    chain.IsFragment f ∧ f.first ∈ chain.start ∧
      f.actions = Seq.ofList labels ∧ labels.reduceOption = [1, 3] :=
  ((move_and_finiteTraces_iff_fragment chain).2 [1, 3]).mp chain_trace

example : chain.Move 1 [] 2 := by
  apply (move_and_finiteTraces_iff_fragment chain).1 1 2 [] |>.mpr
  refine ⟨⟨1, Seq.ofList [(none, 2)]⟩, [none], ?_, rfl, ⟨1, rfl, rfl⟩,
    by simp [Fragment.actions, Seq.ofList_cons], rfl⟩
  rintro (_ | i) s t a hs hstep
  all_goals simp only [Fragment.states, Seq.ofList_cons, Seq.ofList_nil, Seq.map_cons,
    Seq.map_nil, Seq.get?_cons_zero, Seq.get?_cons_succ, Seq.get?_nil, Option.some.injEq,
    Prod.mk.injEq, reduceCtorEq] at hs hstep
  rcases hstep with ⟨rfl, rfl⟩
  subst s
  simp [chain]

example : chain.Move 2 [3] 3 ∧ (2 : Fin 4) ∉ chain.start := by
  constructor
  · apply (move_and_finiteTraces_iff_fragment chain).1 2 3 [3] |>.mpr
    refine ⟨⟨2, Seq.ofList [(some 3, 3)]⟩, [some 3], ?_, rfl,
      ⟨1, rfl, rfl⟩, by simp [Fragment.actions, Seq.ofList_cons], rfl⟩
    rintro (_ | i) s t a hs hstep
    all_goals simp only [Fragment.states, Seq.ofList_cons, Seq.ofList_nil, Seq.map_cons,
      Seq.map_nil, Seq.get?_cons_zero, Seq.get?_cons_succ, Seq.get?_nil, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq] at hs hstep
    rcases hstep with ⟨rfl, rfl⟩
    subst s
    simp [chain]
  · simp [chain]

example : ¬fragment.EndsAt 2 := by
  rintro ⟨(_ | _ | _ | _ | i), hs, hstop⟩ <;>
    simp [fragment, Fragment.states, Seq.ofList_cons] at hs hstop

example : [3] ∉ chain.finiteTraces := by
  rw [chain.mem_finiteTraces_iff]
  rintro ⟨s, hs, t, labels, hlabels, hm⟩
  have hs0 : s = 0 := hs
  subst s
  cases hm with
  | refl => simp [List.reduceOption] at hlabels
  | @stepL _ a u labels _ hstep _ =>
    have ha : a = some 1 := by simpa [chain] using hstep.2
    subst a
    simp [List.reduceOption] at hlabels

end CSLibExtTest.ComputerScience.AutomataTraceInclusion
