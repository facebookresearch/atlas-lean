/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Decidability.MultiHeadAutomaton
import Mathlib.Tactic.FinCases

open Cslib.Automata Cslib.Automata.MultiHeadAutomaton
open scoped Computability

-- The input is surrounded by distinct markers, including when it is empty.
example : readTape ([] : List Bool) 0 = .leftEnd := by decide +kernel
example : readTape ([] : List Bool) 1 = .rightEnd := by decide +kernel
example : readTape [true, false] 1 = .letter true := by decide +kernel
example : readTape [true, false] 2 = .letter false := by decide +kernel
example : readTape [true, false] 3 = .rightEnd := by decide +kernel

private def advanceHead : Fin 2 → SignType := fun i => if i = 0 then 1 else -1

-- Both heads must scan true; in one step head zero moves right and head one moves left.
-- The new state has no commands.
private def table (s : Bool) (a : Fin 2 → HeadSymbol Bool) : Set (Bool × (Fin 2 → SignType)) :=
  if s = false ∧ a 0 = .letter true ∧ a 1 = .letter true then {(true, advanceHead)} else ∅

private def twoHeads : MultiHeadAutomaton Bool Bool 2 where
  heads_pos := by decide +kernel
  start := false
  final := {true}
  transitions := table
  respectsEnds := by
    intro s a c hc i
    by_cases h : s = false ∧ a 0 = .letter true ∧ a 1 = .letter true
    · have hc' : c = (true, advanceHead) := by simpa [table, h] using hc
      subst c
      fin_cases i
      · constructor
        · intro _
          decide +kernel
        · intro he
          change a 0 = HeadSymbol.rightEnd at he
          have impossible : HeadSymbol.letter true = HeadSymbol.rightEnd := h.2.1.symm.trans he
          cases impossible
      · constructor
        · intro he
          change a 1 = HeadSymbol.leftEnd at he
          have impossible : HeadSymbol.letter true = HeadSymbol.leftEnd := h.2.2.symm.trans he
          cases impossible
        · intro _
          decide +kernel
    · have he : c ∈ (∅ : Set (Bool × (Fin 2 → SignType))) := by
        simpa only [table, ite_eq_right h] using hc
      exact he.elim

private def after : Config Bool 2 [true] := ⟨true, fun i => if i = 0 then 2 else 0⟩

private theorem firstStep : twoHeads.Step (twoHeads.initial [true]) after := by
  refine ⟨advanceHead, ?_, ?_⟩
  · have h₀ : readTape [true] ((twoHeads.initial [true]).pos 0) = .letter true :=
      by decide +kernel
    have h₁ : readTape [true] ((twoHeads.initial [true]).pos 1) = .letter true :=
      by decide +kernel
    change (true, advanceHead) ∈ table false (fun i => readTape [true]
      ((twoHeads.initial [true]).pos i))
    simp [table, h₀, h₁]
  · intro i
    fin_cases i <;> decide +kernel

example : [true] ∈ twoHeads.language := by
  refine ⟨after, Relation.ReflTransGen.single firstStep, rfl, ?_⟩
  change table true (fun i => readTape [true] (after.pos i)) = ∅
  simp [table]

-- Keep the control in its starting state but put the second head at the right marker.
-- Inspecting only the first head would wrongly enable a command.
private def splitView : Config Bool 2 [true] := ⟨false, fun i => if i = 0 then 1 else 2⟩

example : twoHeads.Halted splitView := by
  have h : readTape [true] (splitView.pos 1) = .rightEnd := by decide +kernel
  change table false (fun i => readTape [true] (splitView.pos i)) = ∅
  simp [table, h]

example : readTape ([] : List Bool) ((twoHeads.initial []).pos 0) = .rightEnd :=
  by decide +kernel

-- A final state with a stay command never halts, so it does not accept any word.
private def loopingFinal : MultiHeadAutomaton Bool Unit 1 where
  heads_pos := by decide +kernel
  start := ()
  final := Set.univ
  transitions _ _ := { ((), fun _ => 0) }
  respectsEnds := by
    intro s a c hc i
    have e : c = ((), fun _ => (0 : SignType)) := hc
    subst c
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

example (w : List Bool) : w ∉ loopingFinal.language := by
  rintro ⟨c, _, _, hc⟩
  change ({((), fun _ : Fin 1 => (0 : SignType))} : Set _) = ∅ at hc
  have h : ((), fun _ : Fin 1 => (0 : SignType)) ∈
      ({((), fun _ : Fin 1 => (0 : SignType))} : Set _) := rfl
  rw [hc] at h
  exact h

-- Halting in a non-final state rejects: on `[false]`, no command applies at the start.
example : [false] ∉ twoHeads.language := by
  rintro ⟨c, hrun, hfinal, -⟩
  rcases hrun.cases_head with rfl | ⟨d, ⟨m, hm, -⟩, -⟩
  · exact Bool.false_ne_true hfinal
  · have h₀ : readTape [false] ((twoHeads.initial [false]).pos 0) = .letter false := by
      decide +kernel
    change (d.state, m) ∈ table false
      (fun i => readTape [false] ((twoHeads.initial [false]).pos i)) at hm
    simp [table, h₀] at hm

-- A partial transition table can still be deterministic.
private theorem twoHeads_deterministic : twoHeads.IsDeterministic := by
  intro s scanned
  change (table s scanned).Subsingleton
  unfold table
  split <;> simp

example (c : Config Bool 2 [true]) (h : twoHeads.Step (twoHeads.initial [true]) c) :
    c = after :=
  twoHeads_deterministic.step_unique h firstStep

-- The same transition that moves the first head right moves the second head left.
example : ¬ twoHeads.IsOneWay := by
  intro h
  let scanned : Fin 2 → HeadSymbol Bool := fun _ => .letter true
  have hm : (true, advanceHead) ∈ twoHeads.transitions false scanned := by
    change (true, advanceHead) ∈ table false scanned
    simp [table, scanned]
  exact h false scanned (true, advanceHead) hm 1 (by decide +kernel)

private theorem loopingFinal_oneWay : loopingFinal.IsOneWay := by
  intro s scanned command hm i
  have hc : command = ((), fun _ : Fin 1 => (0 : SignType)) := hm
  subst command
  change (0 : SignType) ≠ -1
  decide +kernel

private theorem loopingFinal_stay (w : List Bool) :
    loopingFinal.Step (loopingFinal.initial w) (loopingFinal.initial w) := by
  refine ⟨fun _ => 0, rfl, fun i => ?_⟩
  simp

-- A one-way step need not advance: staying put satisfies the nondecrease guarantee.
example (w : List Bool) : (loopingFinal.initial w).pos 0 ≤ (loopingFinal.initial w).pos 0 :=
  loopingFinal_oneWay.pos_le (loopingFinal_stay w) 0
