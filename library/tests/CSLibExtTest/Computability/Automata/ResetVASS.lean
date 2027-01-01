/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.ResetVASS

open Cslib Cslib.Automata

namespace CSLibExtTest.Computability.Automata.ResetVASS

open scoped Classical in
private noncomputable def machine : ResetVASS Bool Bool 2 where
  init := false
  final := {true}
  transitions := {(false, [], 0, some ⟨1, by decide⟩, true),
    (true, [false, true], 0, none, true), (false, [true], 1, some ⟨-1, by decide⟩, true)}

-- One silent step accepts from a nonfinal state, with a nonzero counter at the end.
example : machine.init ∉ machine.final ∧ [] ∈ machine.language := by
  refine ⟨by simp [machine], [[]], (true, ![1, 0]), .single _ ?_, by simp [machine], rfl⟩
  exact machine.tr_iff.mpr ⟨0, some ⟨1, by decide⟩, by simp [machine], by decide, rfl⟩

-- Resetting the first counter on a two-letter word preserves the second.
example : machine.toLTS.Tr (true, ![3, 9]) [false, true] (true, ![0, 9]) :=
  machine.tr_iff.mpr ⟨0, none, by simp [machine], by decide, rfl⟩

-- A decrement from zero is blocked for every possible target vector.
example (v : Fin 2 → ℕ) : ¬machine.toLTS.Tr (false, 0) [true] (true, v) := by
  intro h
  obtain ⟨i, op, he, _, hi⟩ := machine.tr_iff.mp h
  simp [machine] at he
  obtain ⟨rfl, rfl⟩ := he
  change (v 1 : ℤ) = 0 + (-1) at hi
  omega

example : machine.language ∈ ResetVASS.languages Bool := machine.language_mem_languages

private def silent : ResetVASS Bool Bool 0 := ⟨true, {true}, ∅⟩

example : [] ∈ silent.language := silent.nil_mem_language rfl

example : [true] ∉ silent.language := by simp [silent.mem_language_zero_iff]

private def addOne : ResetVASS Bool Bool 1 :=
  ⟨false, {true}, {(false, [true], 0, some ⟨1, by decide⟩, true)}⟩

private def net : CounterNetsWanted.CounterNet Bool Bool 1 :=
  ⟨{false}, {true}, {(false, true, Pi.single 0 1, true)}⟩

example : addOne.language = net.language := by
  apply addOne.language_eq_counterNet net rfl (by ext; simp [addOne, net])
  · intro p w i o q he
    simp [addOne] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, rfl, rfl⟩
  · intro p a v q
    simp [net, addOne]
    grind

end CSLibExtTest.Computability.Automata.ResetVASS
