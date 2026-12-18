/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.NA.MonitorCounters

/-! # Tests for automata with monitor counters -/

namespace Cslib.Automata.MonitorCounters

example : Command.start.next none = some (some 0) := rfl
example : Command.start.next (some 0) = none := rfl
example : Command.stop.next none = none := rfl
example : Command.stop.next (some (-5)) = some none := rfl
example : (Command.add (-5)).next none = some none := rfl
example : (Command.add (-5)).next (some 2) = some (some (-3)) := rfl

-- The second counter starts later and stops earlier. Counter zero reaches 5,
-- not 7, and the reported sequence begins with 5, not with counter one's zero.
private def commands (p : Fin 4) (j : Fin 2) : Command :=
  if j = 0 then
    if p = 0 then .start else if p = 1 then .add 7 else if p = 2 then .add (-2) else .stop
  else
    if p = 1 then .start else if p = 2 then .stop else .add 0

private def cells (p : Fin 4) (j : Fin 2) : Option Int :=
  if j = 0 then
    if p = 0 then none else if p = 1 then some 0 else if p = 2 then some 7 else some 5
  else
    if p = 2 then some 0 else none

private def edge (p : Fin 4) : Edge 1 1 2 := (0, (0, commands p), 0)

private def machine : Automaton 1 1 2 where
  initial := [0]
  accepting := [0]
  edges := [edge 0, edge 1, edge 2, edge 3]
  oneStart := by
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide +kernel

private def phase (i : Nat) : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩

private theorem phase_cases (p : Fin 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
  revert p
  decide +kernel

private theorem phase_succ (i : Nat) : phase (i + 1) = phase i + 1 := by
  apply Fin.ext
  exact Nat.add_mod i 1 4

private def w : Nat → Fin 1 := fun _ => 0

private def run : Run machine w where
  state := fun _ => 0
  cmd := fun i => commands (phase i)
  cell := fun i => cells (phase i)
  control := {
    start := by simp [Automaton.toControl, machine]
    trans := by
      intro i
      change edge (phase i) ∈ machine.edges
      rcases phase_cases (phase i) with h | h | h | h <;> simp [machine, h] }
  initialCells := by decide +kernel
  stepCells := by
    intro i j
    rw [phase_succ]
    have step (p : Fin 4) (j : Fin 2) :
        (commands p j).next (cells p j) = some (cells (p + 1) j) := by
      revert p j
      decide +kernel
    exact step _ _

private theorem accepts : run.Accepting := by
  refine ⟨⟨0, by simp [machine], Filter.Eventually.frequently (Filter.Eventually.of_forall
    (fun _ => rfl))⟩, ⟨0, ?_⟩, ?_⟩
  · refine Filter.frequently_atTop.2 fun b => ⟨4 * b, by omega, ?_⟩
    have h : phase (4 * b) = 0 := Fin.ext (by simp [phase])
    simp [run, commands, h]
  · intro i j hj
    have hf (p : Fin 4) (j : Fin 2) : commands p j = .start →
        (p = 0 ∧ j = 0) ∨ (p = 1 ∧ j = 1) := by
      revert p j
      decide +kernel
    rcases hf _ _ hj with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
    · refine ⟨i + 3, by omega, ?_⟩
      have h : phase (i + 3) = 3 := by
        rw [show i + 3 = i + 1 + 1 + 1 by omega, phase_succ, phase_succ, phase_succ, hi]
        decide +kernel
      simp [run, commands, h]
    · refine ⟨i + 1, by omega, ?_⟩
      have h : phase (i + 1) = 2 := by rw [phase_succ, hi]; decide +kernel
      simp [run, commands, h]

private theorem first_report : run.Reports 0 5 := by
  refine ⟨0, 3, rfl, by decide, rfl, ?_, rfl⟩
  intro l hl hu
  have h : l = 1 ∨ l = 2 := by omega
  rcases h with rfl | rfl <;> decide +kernel

private theorem second_report : run.Reports 1 0 :=
  ⟨1, 2, rfl, by decide, rfl, fun l hl hu => by omega, rfl⟩

example : run.output accepts 0 = 5 := by
  apply run.reports_unique _ first_report
  have h := run.reports_output accepts 0
  rwa [Nat.nth_zero_of_zero (show run.Starts 0 from ⟨0, rfl⟩)] at h

example : run.output accepts 1 = 0 := by
  apply run.reports_unique _ second_report
  have h : Nat.nth run.Starts 1 = 1 := by
    apply Nat.nth_of_forall
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  simpa only [h] using run.reports_output accepts 1

private def neverAccepts : Automaton 1 1 2 := { machine with accepting := [] }

example : neverAccepts.value (fun _ => 0) w = ⊤ := by
  apply neverAccepts.value_of_no_run
  intro r h
  obtain ⟨_, hp, _⟩ := h.1
  exact List.not_mem_nil hp

example : machine.value (fun _ => 0) w = 0 := by
  apply le_antisymm
  · exact sInf_le ⟨run, accepts, rfl⟩
  · apply le_sInf
    rintro _ ⟨_, _, rfl⟩
    exact le_rfl

-- Determinism (totality, uniqueness, single initial state) and the threshold problem.
private def single : Automaton 1 1 2 where
  initial := [0]
  accepting := [0]
  edges := [edge 0]
  oneStart := by
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    subst he
    decide +kernel

example : single.Deterministic := by
  refine ⟨⟨0, by simp [single], fun p _ => Subsingleton.elim _ _⟩,
    fun p l => ⟨(0, commands 0), ?_, ?_⟩⟩
  · obtain rfl : p = 0 := Subsingleton.elim _ _
    obtain rfl : l = 0 := Subsingleton.elim _ _
    simp [single, edge]
  · rintro ⟨t, c⟩ h
    simp only [single, edge, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, ⟨-, rfl⟩, rfl⟩ := h
    rfl

-- Two edges from the same state and letter carry different commands.
example : ¬ machine.Deterministic := by
  rintro ⟨-, h⟩
  obtain ⟨_, -, huniq⟩ := h 0 0
  have h0 := huniq (0, commands 0) (by simp [machine, edge])
  have h1 := huniq (0, commands 1) (by simp [machine, edge])
  have hc := congrFun (Prod.mk.inj (h0.trans h1.symm)).2 0
  revert hc
  decide +kernel

private def noEdges : Automaton 1 1 2 :=
  { machine with edges := [], oneStart := by simp }

-- Determinism includes totality.
example : ¬ noEdges.Deterministic := by
  rintro ⟨-, h⟩
  obtain ⟨_, hmem, -⟩ := h 0 0
  simp [noEdges] at hmem

private def twoInit : Automaton 2 1 0 where
  initial := [0, 1]
  accepting := [0]
  edges := [(0, (0, fun i => Fin.elim0 i), 0), (1, (0, fun i => Fin.elim0 i), 1)]
  oneStart := fun _ _ i => Fin.elim0 i

-- Determinism requires a single initial state.
example : ¬ twoInit.Deterministic := by
  rintro ⟨⟨p, -, hp⟩, -⟩
  have h0 := hp 0 (by simp [twoInit])
  have h1 := hp 1 (by simp [twoInit])
  exact absurd (h0.trans h1.symm) (by decide)

-- The threshold question accepts a word whose value equals the threshold.
example : machine.ThresholdNonempty (fun _ => 0) 0 :=
  ⟨w, by
    have h : machine.value (fun _ => 0) w ≤ 0 := sInf_le ⟨run, accepts, rfl⟩
    simpa using h⟩

-- Without accepting runs no word has finite value.
example : ¬ neverAccepts.ThresholdNonempty (fun _ => 0) 5 := by
  rintro ⟨v, hv⟩
  rw [neverAccepts.value_of_no_run _ v (fun r h => by
    obtain ⟨_, hp, _⟩ := h.1
    exact List.not_mem_nil hp)] at hv
  exact (not_le.mpr (EReal.coe_lt_top _)) hv


-- The same periodic machine uses only letter 0 of a two-letter alphabet.
private def liftEdge (e : Edge 1 1 2) : Edge 1 2 2 := (e.1, (0, e.2.1.2), e.2.2)

private def onlyZero : Automaton 1 2 2 where
  initial := machine.initial
  accepting := machine.accepting
  edges := machine.edges.map liftEdge
  oneStart := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact machine.oneStart f hf

private def liftedRun : Run onlyZero (fun _ => 0) where
  state := run.state
  cmd := run.cmd
  cell := run.cell
  control := {
    start := run.control.start
    trans := fun i => List.mem_map.mpr ⟨_, run.control.trans i, rfl⟩ }
  initialCells := run.initialCells
  stepCells := run.stepCells

private theorem liftedAccepts : liftedRun.Accepting := accepts

private theorem noOneRun (r : Run onlyZero (fun _ => 1)) : False := by
  obtain ⟨e, _, he⟩ := List.mem_map.mp (r.control.trans 0)
  have impossible := congrArg (fun f : Edge 1 2 2 => f.2.1.1) he
  exact (by decide : (0 : Fin 2) ≠ 1) impossible

-- There exists a word meeting the threshold, but not every word meets it.
example : onlyZero.ThresholdNonempty (fun _ => 0) 0 ∧
    ¬ (∀ v, onlyZero.value (fun _ => 0) v ≤ 0) := by
  refine ⟨⟨fun _ => 0, ?_⟩, ?_⟩
  · have h : onlyZero.value (fun _ => 0) (fun _ => 0) ≤ 0 :=
      sInf_le ⟨liftedRun, liftedAccepts, rfl⟩
    simpa using h
  · intro h
    have hOne := h (fun _ => 1)
    rw [onlyZero.value_of_no_run _ _ (fun r _ => noOneRun r)] at hOne
    exact (not_le.mpr (EReal.coe_lt_top (0 : ℝ))) hOne

end Cslib.Automata.MonitorCounters
