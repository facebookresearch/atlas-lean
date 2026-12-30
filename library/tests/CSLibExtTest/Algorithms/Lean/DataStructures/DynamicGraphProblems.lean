/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.DynamicGraphProblems

/-!
# Tests for dynamic graph problems

Switch vertices of the complete graph on two vertices. Check both kinds of operations
on a single history and show that spare query time cannot pay for an update. Check
that a free answer and a removal labeled as an insertion are both rejected.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DynamicGraph

open CellProbe (logicalState)
open Cslib.Computability.Machines.WordRAM
open MeasureTheory

private abbrev network := fixedConnectivity (⊤ : SimpleGraph Bool) false true

private abbrev history : List ((Change × Bool) ⊕ Unit) :=
  [.inr (), .inl (.add, true), .inr (), .inl (.remove, true)]

example : network.HasMode .fullyDynamic := fun d ↦ ⟨(d, false), rfl⟩

example : ¬ network.HasMode .partiallyDynamic := by
  rw [network.partiallyDynamic_iff]
  exact fun h ↦ h fun d ↦ ⟨(d, false), rfl⟩

-- Relabeling every switch as an insertion would violate Problem.effect.
example : ¬ ∀ S op, network.elements (network.update S op) =
    insert (network.target op) (network.elements S) := by
  intro h
  have he := h {true} (.remove, true)
  change ({true} : Set Bool) \ {true} = insert true {true} at he
  simp at he

example : network.update {true} (.add, true) = {true} ∧
    network.update ∅ (.remove, true) = ∅ := by
  simp [network, fixedConnectivity, subgraphConnectivity]

example : network.answer (logicalState {false} network.update (history.take 3)) () := by
  change network.answer (insert true {false}) ()
  refine ⟨by simp, by simp, SimpleGraph.Adj.reachable ?_⟩
  rw [SimpleGraph.induce_adj]
  exact (SimpleGraph.top_adj _ _).mpr (by decide)

example : ¬ network.answer (logicalState {false} network.update history) () := by
  change ¬ network.answer (insert true {false} \ {true}) ()
  rintro ⟨_, ht, _⟩
  exact ht.2 rfl

example : ¬ (subgraphConnectivity (⊤ : SimpleGraph Bool)).answer ∅ (false, false) :=
  fun ⟨hs, _⟩ ↦ hs

-- These abstract charges test the arithmetic before any machine is chosen.
-- Updates cost one. Only the first query in this history incurs a charge.
private def exampleAlgorithm : Algorithm (Set Bool) (Change × Bool) Unit Prop Unit where
  seeds := ⟨()⟩
  preprocess _ _ := 1
  cost _ _ l op := if op.isLeft || l.isEmpty then 1 else 0
  output _ g l q := network.answer (logicalState g network.update l) q

example : network.Correct exampleAlgorithm := fun _ _ _ _ _ ↦ rfl

example [MeasurableSpace Unit] (μ : ProbabilityMeasure Unit) :
    network.RandomizedCorrect exampleAlgorithm μ := by
  intro g _ l q
  simp [exampleAlgorithm]
  exact div_le_one_of_le₀ (by norm_num) (by norm_num)

example : exampleAlgorithm.total () {false} history Sum.isLeft = 2 ∧
    exampleAlgorithm.total () {false} history Sum.isRight = 1 := by decide

-- Even correct abstract answers cannot justify a zero-step implementation.
private def freeAnswers := { exampleAlgorithm with
  preprocess := fun _ _ ↦ 0, cost := fun _ _ _ _ ↦ 0 }

example (I : RAMInterface (Set Bool) (Change × Bool) Unit Prop Unit) :
    ¬ network.Realized freeAnswers I := by
  intro h
  obtain ⟨_, state, _, calls, answers⟩ := h {false} (Set.mem_univ _) ()
  have hc := (calls [] (.inr ())).2.2.2
  have ho := (answers [] ()).1
  rw [show freeAnswers.cost () {false} [] (.inr ()) = 0 from rfl, runExact_zero] at hc
  split at hc
  · rw [← Option.some.inj hc] at ho
    simp [RAMInterface.startCall] at ho
  · contradiction

example (I : RAMInterface (Set Bool) (Change × Bool) Unit Prop Unit) :
    ¬ network.Amortized exampleAlgorithm I (fun _ _ ↦ ⟨1, 0, 2⟩) := by
  intro h
  have hu := ((h.2 {false} (Set.mem_univ _) ()).2 history).1
  have ht : exampleAlgorithm.total () {false} history Sum.isLeft = 2 := by decide
  rw [ht] at hu
  norm_num at hu

-- A single query returns the code [0] on a graph with one vertex and no edges.
private def single : Problem Unit Empty Unit Unit where
  inputs := Set.univ
  Vertex _ := Unit
  Edge _ := Empty
  endpoints _ := Empty.elim
  finite _ := ⟨inferInstance, inferInstance⟩
  update _ := Empty.elim
  change := Empty.elim
  Element := Empty
  elements _ := ∅
  target := Empty.elim
  effect _ u := u.elim
  answer _ _ := ()

private def singleRAM : RAMInterface Unit Empty Unit Unit Unit where
  setup := [.literal 0 2]
  serve := [.literal 0 2]
  width n := n.log2 + 2
  space := id
  seed _ := []
  graph := ⟨fun _ ↦ [], fun _ _ _ ↦ Subsingleton.elim _ _⟩
  operation := ⟨fun _ ↦ [], by
    rintro (u | ⟨⟩) (v | ⟨⟩) _ <;> first | contradiction | rfl⟩
  answer := ⟨fun _ ↦ [0], fun _ _ _ ↦ Subsingleton.elim _ _⟩

private def singleAlgorithm : Algorithm Unit Empty Unit Unit Unit where
  seeds := ⟨()⟩
  preprocess _ _ := 1
  cost _ _ _ _ := 1
  output _ _ _ _ := ()

private def boundary : State 2 1 :=
  ⟨1, Function.update (fun _ ↦ 0) 0 2, fun _ ↦ 0⟩

example : single.WorstCase singleAlgorithm singleRAM (fun _ _ ↦ ⟨1, 1, 1⟩) := by
  refine ⟨?_, by simp [singleAlgorithm]⟩
  intro g _ r
  refine ⟨?_, fun _ ↦ boundary, ?_, ?_, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  · change ∀ x ∈ [0], x < 2 ^ 2
    simp
  · apply (runsIn_iff ..).mpr
    constructor
    · intro n
      refine ⟨le_rfl, ?_⟩
      exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · let mem : Fin 1 → BitVec 2 := fun i ↦
        if h : i.val < 1 then BitVec.ofNat 2 ([0].get ⟨i.val, h⟩) else 0
      change runExact [.literal 0 2] 1 (⟨0, fun _ ↦ 0, mem⟩ : State 2 1) = some boundary
      have hm : mem = fun _ ↦ 0 := by
        funext i
        rw [Fin.eq_zero i]
        rfl
      simp [hm, runExact_succ, step_literal, runExact_zero, boundary]
  · intro l op
    refine ⟨Nat.zero_le _, Nat.zero_lt_succ 3, ?_, ?_⟩
    · rw [show singleRAM.operation op = [] from rfl]
      simp
    change runExact [.literal 0 2] 1 (RAMInterface.startCall boundary []) = some boundary
    have h : RAMInterface.startCall boundary [] = ⟨0, fun _ ↦ 0, fun _ ↦ 0⟩ := by
      simp [RAMInterface.startCall, boundary, Function.update_apply]
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    rw [h]
    simp [runExact_succ, step_literal, runExact_zero, boundary]

end Cslib.Algorithms.Lean.DynamicGraph
