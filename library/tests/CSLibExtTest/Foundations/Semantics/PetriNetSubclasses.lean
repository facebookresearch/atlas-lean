/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Foundations.Semantics.PetriNetSubclasses
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for state machines, marked graphs and free-choice nets

* `ring`: two places and two transitions in a cycle, `p₀ → t₀ → p₁ → t₁ → p₀`, with one token
  on `p₀`. It is a state machine, a marked graph and a free-choice net, its two transitions form
  a directed circuit, and that circuit carries one token.
* `fork`: one place with two output transitions and no output places. It is a free-choice net,
  but neither a state machine nor a marked graph.
* `confusion`: the place `p₀` feeds `t₀` and `t₁`, and `p₁` also feeds `t₁`, so `p₀` has two
  output transitions and is not the only input place of `t₁`: the net is not free-choice.
-/

namespace Cslib.PetriNetSubclassesTest

open MarkedPlaceTransitionNet PlaceTransitionNet

private def ring : MarkedPlaceTransitionNet (Fin 2) (Fin 2) where
  nonempty := ⟨.inl 0⟩
  input p t := if p = t then 1 else 0
  output t p := if p = t + 1 then 1 else 0
  initial p := if p = 0 then 1 else 0

private def fork : MarkedPlaceTransitionNet Unit (Fin 2) where
  nonempty := ⟨.inl ()⟩
  input _ _ := 1
  output _ _ := 0
  initial _ := 0

private def confusion : MarkedPlaceTransitionNet (Fin 2) (Fin 2) where
  nonempty := ⟨.inl 0⟩
  input p t := if p = 0 ∨ t = 1 then 1 else 0
  output _ _ := 0
  initial _ := 0

example : ring.IsStateMachine := by
  intro t
  simp only [ExistsUnique, preset, postset, weight, Set.mem_ofPred_eq, ring]
  fin_cases t <;> decide

example : ring.IsMarkedGraph := by
  intro p
  simp only [ExistsUnique, preset, postset, weight, Set.mem_ofPred_eq, ring]
  fin_cases p <;> decide

example : ring.IsFreeChoice := by
  intro p
  left
  have key : ∀ x ∈ ring.postset (.inl p), x = .inr p := by
    intro x hx
    rcases x with q | t
    · simp [postset, weight] at hx
    · simp only [postset, weight, Set.mem_ofPred_eq, ring] at hx
      split_ifs at hx with h
      · rw [h]
      · exact absurd hx (lt_irrefl 0)
  intro x hx y hy
  rw [key x hx, key y hy]

-- The circuit `t₀ → p₁ → t₁ → p₀ → t₀`: the place after `t j` is `j + 1`.
example : ring.IsDirectedCircuit (k := 2) id (fun j => j + 1) := by
  refine ⟨Function.injective_id, fun j => ?_⟩
  simp [preset, weight, ring]

example : circuitTokens ring.initial (fun j : Fin 2 => j + 1) = 1 := by
  decide

example : fork.IsFreeChoice := by
  intro p
  right
  ext x
  rcases x with q | t
  · simp [preset, postset, weight, fork]
  · simp [preset, postset, weight, fork]

example : ¬fork.IsStateMachine := by
  intro h
  obtain ⟨p, hp, -⟩ := (h 0).2
  simp [postset, weight, fork] at hp

example : ¬fork.IsMarkedGraph := by
  intro h
  obtain ⟨t, -, ht⟩ := (h ()).2
  have h0 := ht 0 (by simp [postset, weight, fork])
  have h1 := ht 1 (by simp [postset, weight, fork])
  exact absurd (h0.trans h1.symm) (by decide)

example : ¬confusion.IsFreeChoice := by
  intro h
  rcases h 0 with h | h
  · have := h (show Sum.inr 0 ∈ confusion.postset (.inl 0) by simp [postset, weight, confusion])
      (show Sum.inr 1 ∈ confusion.postset (.inl 0) by simp [postset, weight, confusion])
    simp at this
  · have h1 : Sum.inl 1 ∈ ⋃ y ∈ confusion.postset (.inl 0), confusion.preset y :=
      Set.mem_biUnion (x := Sum.inr 1) (by simp [postset, weight, confusion])
        (by simp [preset, weight, confusion])
    rw [h] at h1
    simp at h1

end Cslib.PetriNetSubclassesTest
