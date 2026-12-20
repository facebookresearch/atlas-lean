/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.PDL.ParallelPDL

open Cslib.PDL.Parallel

namespace ParallelPDLTests

private abbrev State := Fin 7

-- Only (0, 1) composes to 4, whereas (2, 3) has two compositions, 5 and 6.
private def model : Model State Unit Bool where
  base := ⟨fun a s t ↦ if a then s = 1 ∧ t = 3 else s = 0 ∧ t = 2, fun s _ ↦ s = 5⟩
  compose := fun l r ↦ {s | (l = 0 ∧ r = 1 ∧ s = 4) ∨ (l = 2 ∧ r = 3 ∧ (s = 5 ∨ s = 6))}
  nonempty_world := ⟨0⟩

private def runBoth : Program Unit Bool := .parallel (.atomic false) (.atomic true)

example : ProgRel model runBoth 4 5 :=
  ⟨0, 1, 2, 3, Or.inl ⟨rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl, Or.inl rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

private theorem runBoth_six : ProgRel model runBoth 4 6 :=
  ⟨0, 1, 2, 3, Or.inl ⟨rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl, Or.inr rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

-- Successful execution need not work for every decomposition of the source.
private def ambiguousSource : Model State Unit Bool :=
  { model with compose := fun l r ↦ {s | s ∈ model.compose l r ∨ (l = 1 ∧ r = 0 ∧ s = 4)} }

example : ProgRel ambiguousSource runBoth 4 6 :=
  ⟨0, 1, 2, 3, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩), Or.inl (Or.inr ⟨rfl, rfl, Or.inr rfl⟩),
    ⟨rfl, rfl⟩, rfl, rfl⟩

-- Parallel composition must reconstruct a target from the results of the component programs.
example : ¬ ProgRel model runBoth 4 4 := by
  rintro ⟨_, _, _, _, _, h, hL, _⟩
  rcases h with ⟨h0, _, _⟩ | ⟨_, _, h5 | h6⟩
  · exact (by decide : (2 : State) ≠ 0) (hL.2.symm.trans h0)
  · exact (by decide : (4 : State) ≠ 5) h5
  · exact (by decide : (4 : State) ≠ 6) h6

-- The actual source must decompose into states on which both programs can run.
example : ¬ ProgRel model runBoth 5 5 := by
  rintro ⟨_, _, _, _, h, _, hL, _⟩
  rcases h with ⟨_, _, h4⟩ | ⟨h2, _, _⟩
  · exact (by decide : (5 : State) ≠ 4) h4
  · exact (by decide : (0 : State) ≠ 2) (hL.1.symm.trans h2)

private theorem composition_at_four {l r : State} (h : 4 ∈ model.compose l r) :
    l = 0 ∧ r = 1 := by
  rcases h with ⟨hl, hr, _⟩ | ⟨_, _, h5 | h6⟩
  · exact ⟨hl, hr⟩
  · exact False.elim ((by decide : (4 : State) ≠ 5) h5)
  · exact False.elim ((by decide : (4 : State) ≠ 6) h6)

example : ¬ ProgRel model (.parallel (.atomic true) (.atomic true)) 4 5 := by
  rintro ⟨_, _, _, _, h, _, hL, _⟩
  exact (by decide : (0 : State) ≠ 1) ((composition_at_four h).1.symm.trans hL.1)

example : ¬ ProgRel model (.parallel (.atomic false) (.atomic false)) 4 5 := by
  rintro ⟨_, _, _, _, h, _, _, hR⟩
  exact (by decide : (1 : State) ≠ 0) ((composition_at_four h).2.symm.trans hR.1)

example : ProgRel model .recoverLeft 4 0 := ⟨1, Or.inl ⟨rfl, rfl, rfl⟩⟩
example : ProgRel model .recoverRight 4 1 := ⟨0, Or.inl ⟨rfl, rfl, rfl⟩⟩
example : ProgRel model .storeLeft 0 4 := ⟨1, Or.inl ⟨rfl, rfl, rfl⟩⟩
example : ProgRel model .storeRight 1 4 := ⟨0, Or.inl ⟨rfl, rfl, rfl⟩⟩

example : ¬ ProgRel model .storeRight 0 4 := by
  rintro ⟨_, h⟩
  exact (by decide : (0 : State) ≠ 1) (composition_at_four h).2

example : ProgRel model (.seq .recoverLeft (.atomic false)) 4 2 :=
  ⟨0, ⟨1, Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl, rfl⟩

example : ¬ ProgRel model (.seq (.atomic false) .recoverLeft) 4 2 := by
  rintro ⟨_, h, _⟩
  exact (by decide : (4 : State) ≠ 0) h.1

example : ProgRel model (.star runBoth) 6 6 := Relation.ReflTransGen.refl
example : ProgRel model (.star runBoth) 4 6 := Relation.ReflTransGen.single runBoth_six

-- State 6 is a possible target but has no outgoing parallel step. Iteration cannot reach 4.
example : ¬ ProgRel model (.star runBoth) 6 4 := by
  intro h
  rcases Relation.ReflTransGen.cases_head h with h | ⟨_, ⟨_, _, _, _, hs, _, hL, _⟩, _⟩
  · exact (by decide : (6 : State) ≠ 4) h
  · rcases hs with ⟨_, _, h4⟩ | ⟨h2, _, _⟩
    · exact (by decide : (6 : State) ≠ 4) h4
    · exact (by decide : (0 : State) ≠ 2) (hL.1.symm.trans h2)

example : ProgRel model (.test (.atom ())) 5 5 := ⟨rfl, rfl⟩
example : ¬ ProgRel model (.test (.atom ())) 5 6 := fun h ↦ (by decide : (5 : State) ≠ 6) h.1
example : ¬ ProgRel model (.test (.atom ())) 4 4 := fun h ↦ (by decide : (4 : State) ≠ 5) h.2

-- The atom holds at one parallel-program result, but the box checks both results.
example : ¬ Sat model (.box runBoth (.atom ())) 4 :=
  fun h ↦ (by decide : (6 : State) ≠ 5) (h 6 runBoth_six)

example : ¬ Sat model .bot 5 := id
example : Sat model (.imp .bot (.atom ())) 5 := fun _ ↦ rfl

example : (Program.atomic false : Program Unit Bool).VariableFree := trivial
example : ¬ (Program.seq (.test (.atom ())) (.atomic false) :
    Program Unit Bool).VariableFree := fun h ↦ h.1

example : (Formula.box (.parallel .recoverLeft (.test .bot)) (.imp .bot .bot) :
    Formula Unit Bool).VariableFree := ⟨⟨trivial, trivial⟩, trivial, trivial⟩

example : ¬ (Formula.box (.star (.parallel .recoverLeft (.test (.atom ())))) .bot :
    Formula Unit Bool).VariableFree := fun h ↦ h.1.2

example : Satisfiable (.atom () : Formula Unit Bool) := ⟨State, model, 5, rfl⟩
example : ¬ Valid (.atom () : Formula Unit Bool) :=
  fun h ↦ (by decide : (4 : State) ≠ 5) (h State model 4)

end ParallelPDLTests
