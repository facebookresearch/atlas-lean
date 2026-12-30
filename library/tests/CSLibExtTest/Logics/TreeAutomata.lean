/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.TreeAutomata
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Tests for tree automata on infinite trees

A parity tree automaton on three states with the one-pair chain `E₁ = {0} ⊂ F₁ = {0, 1}` and every
transition allowed. Its parity cells are `∅`, `{0}`, `{1}`, `{2}` and then `∅` again; with the
empty chain every state is outside, in cell `1`. The run with state `0` at the root and `1`
everywhere else sees the odd index `1` once and the even index `2` infinitely often on every path,
so both acceptance conditions hold: only states occurring infinitely often count. When state `0`
recurs on every path, both conditions fail.
-/

namespace CSLibExtTest.Logics.TreeAutomata

open Cslib.Logic.S2S Cslib.Logic.TreeAutomata

/-- Label the root `false` and every other node by the last direction taken. -/
example : Tree.IsRegular (fun w => w.getLast?.getD false) := by
  let B : DFA Bool Bool := { start := false, step := fun _ b => b, accept := ∅ }
  refine ⟨Bool, inferInstance, B, id, fun w => ?_⟩
  rcases List.eq_nil_or_concat' w with rfl | ⟨u, b, rfl⟩
  · rfl
  · simp [B]

/-- Labelling each node by its depth requires infinitely many outputs. -/
example : ¬ Tree.IsRegular (fun w => w.length) := by
  rintro ⟨Q, hQ, B, output, h⟩
  apply Infinite.not_finite (α := ℕ)
  apply Finite.of_surjective output
  intro n
  refine ⟨B.eval (List.replicate n false), ?_⟩
  simpa using (h (List.replicate n false)).symm

/-- A one-pair chain `E₁ = {0} ⊂ F₁ = {0, 1}` on three states, with every transition allowed. -/
def P : ParityTreeAutomaton (Fin 3) Unit where
  initial := 0
  trans := Set.univ
  n := 1
  E := fun _ => {0}
  F := fun _ => {0, 1}
  chainEF := fun _ => by
    refine ⟨by simp, fun h => ?_⟩
    have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h (by simp)
    simp at this
  chainFE := fun i hi => absurd hi (by omega)

/-- The parity cells of the chain: `0` has none, `1` is `E₁`, `2` is `F₁ \ E₁`, and `3` is the
complement of `F₁`. -/
example : P.parityCell 0 = ∅ := by simp [ParityTreeAutomaton.parityCell]

example : P.parityCell 1 = {0} := by simp [ParityTreeAutomaton.parityCell, P]

example : P.parityCell 2 = {1} := by
  ext q
  fin_cases q <;> simp [ParityTreeAutomaton.parityCell, P]

example : P.parityCell 3 = {2} := by
  ext q
  fin_cases q <;> simp [ParityTreeAutomaton.parityCell, P]

example : P.parityCell 4 = ∅ := by simp [ParityTreeAutomaton.parityCell, P]

/-- With the empty chain every state lies outside, in cell `1`. -/
def P₀ : ParityTreeAutomaton (Fin 3) Unit where
  initial := 0
  trans := Set.univ
  n := 0
  E := Fin.elim0
  F := Fin.elim0
  chainEF := fun i => i.elim0
  chainFE := fun i hi => absurd hi (by omega)

example : P₀.parityCell 1 = Set.univ := by simp [ParityTreeAutomaton.parityCell, P₀]

/-- State `0` at the root and `1` everywhere else. -/
def ρ (w : Node) : Fin 3 := if w = [] then 0 else 1

theorem infOnPath_of_eventually {Q : Type*} (ρ : Node → Q) (π : Cslib.ωSequence Bool) (q : Q)
    (h : ∀ᶠ k in Filter.atTop, ρ (π.take k) = q) : infOnPath ρ π = {q} := by
  ext x
  simp only [infOnPath, Cslib.ωSequence.infOcc, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨k, hk, hk'⟩ := (hx.and_eventually h).exists
    exact hk.symm.trans hk'
  · rintro rfl
    exact h.frequently

/-- Only state `1` occurs infinitely often on any path: the root's state `0` is transient. -/
theorem infOnPath_ρ (π : Cslib.ωSequence Bool) : infOnPath ρ π = {1} := by
  apply infOnPath_of_eventually
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [ρ, Cslib.ωSequence.take]

example : P.IsRun (fun _ => ()) ρ := ⟨by simp [ρ, P], fun _ => trivial⟩

/-- The root's state has the odd index `1`, but it is visited once. -/
example : ρ [] ∈ P.parityCell 1 := by simp [ρ, ParityTreeAutomaton.parityCell, P]

/-- The run is successful by the chain condition ... -/
example : P.IsSuccessful ρ := fun π => ⟨⟨0, by simp [P]⟩, by
  rw [infOnPath_ρ]
  refine ⟨by ext q; simp [P], ⟨1, by simp [P]⟩⟩⟩

/-- ... and by the least index occurring infinitely often, `2`. -/
example : P.IsIndexSuccessful ρ := fun π => ⟨1, by
  rw [infOnPath_ρ]
  refine ⟨⟨1, by simp [ParityTreeAutomaton.parityCell, P]⟩, fun j hj => ?_⟩
  interval_cases j <;> ext q <;> simp [ParityTreeAutomaton.parityCell, P]⟩

/-- When the odd-index state `0` recurs on every path, both conditions fail. -/
example : ¬ P.IsSuccessful (fun _ => 0) := by
  intro h
  obtain ⟨k, hE, -⟩ := h (Cslib.ωSequence.const false)
  rw [infOnPath_of_eventually _ _ 0 (Filter.Eventually.of_forall fun _ => rfl)] at hE
  have : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) ∩ P.E k := by simp [P]
  simp [hE] at this

example : ¬ P.IsIndexSuccessful (fun _ => 0) := by
  intro h
  obtain ⟨i, hi, hlow⟩ := h (Cslib.ωSequence.const false)
  rw [infOnPath_of_eventually _ _ 0 (Filter.Eventually.of_forall fun _ => rfl)] at hi hlow
  have h1 := hlow 1
  obtain ⟨q, hq0, hq⟩ := hi
  simp only [Set.mem_singleton_iff] at hq0
  subst hq0
  rcases i with _ | _ | i
  · simp [ParityTreeAutomaton.parityCell] at hq
  · have : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) ∩ P.parityCell 1 := by
      simp [ParityTreeAutomaton.parityCell, P]
    simp [h1 (by omega)] at this
  · have : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) ∩ P.parityCell 1 := by
      simp [ParityTreeAutomaton.parityCell, P]
    simp [h1 (by omega)] at this

end CSLibExtTest.Logics.TreeAutomata
