/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.KilledWalkPower

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for killed-walk powers

Two disjoint seven-cycles with inequality constraints exercise disconnected neighborhoods,
assignment realization, edge identity, immediate and later stopping, survival, local rejection
and acceptance, and the counting and probability conclusions of
`KilledWalkPowerWanted.killed_walk_power_wanted` at degree two and radius two.
-/

@[expose] public section

namespace CSLibExtTest.TheoryOfComputation.KilledWalkPower

open KilledWalkPowerWanted DinurGraphPowering

private abbrev Vertex := ZMod 7 × Bool

private def rotate (e : Vertex × Fin 2) : Vertex × Fin 2 :=
  if e.2 = 0 then ((e.1.1 + 1, e.1.2), 1) else ((e.1.1 - 1, e.1.2), 0)

private def cycles : ConstraintGraph Vertex 2 Bool where
  graph := ⟨rotate, by
    rintro ⟨a, j⟩
    fin_cases j <;> simp [rotate]⟩
  constraint := fun _ x y => x ≠ y
  constraint_reverse := fun _ _ _ => ne_comm

private lemma component (e : Vertex × Fin 2) :
    (cycles.graph.rot e).1.2 = e.1.2 := by
  simp only [cycles, rotate]
  split <;> rfl

private lemma adjacent_component {a b : Vertex} (h : (distanceGraph cycles).Adj a b) :
    a.2 = b.2 := by
  obtain ⟨_, e, he⟩ := (EndpointMapMultigraph.underlyingGraph_adj _ _).mp h
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (component e).symm
  · exact component e

private lemma walk_component {a b : Vertex} (p : (distanceGraph cycles).Walk a b) :
    a.2 = b.2 := by
  induction p with
  | nil => rfl
  | cons h p ih => exact (adjacent_component h).trans ih

private lemma outside : ¬ (distanceGraph cycles).edist
    (0, false) (0, true) ≤ (2 : ℕ∞) := by
  have h : ¬ (distanceGraph cycles).Reachable (0, false) (0, true) := by
    rintro ⟨p⟩
    have hp := walk_component p
    contradiction
  rw [SimpleGraph.edist_eq_top_of_not_reachable h]
  simp

private lemma inside : (distanceGraph cycles).edist
    (0, false) (1, false) ≤ (2 : ℕ∞) := by
  have h : (distanceGraph cycles).Adj (0, false) (1, false) := by
    apply (EndpointMapMultigraph.underlyingGraph_adj _ _).mpr
    exact ⟨by decide, ((0, false), 0), Or.inl ⟨rfl, by simp [cycles, rotate]⟩⟩
  have hd := h.toWalk.edist_le
  exact hd.trans (by norm_num)

example : ∃ c : Coordinates cycles 2,
    (∀ A : Alphabet Bool 2 2,
      opinion cycles c (0, false) A (1, false) =
        some (A (c (0, false) ⟨(1, false), inside⟩)) ∧
      opinion cycles c (0, false) A (0, true) = none) ∧
    (∀ p : Neighborhood cycles 2 (0, false) → Bool,
      ∃ A : Alphabet Bool 2 2, ∀ w : Neighborhood cycles 2 (0, false),
        opinion cycles c (0, false) A w.val = some (p w)) := by
  obtain ⟨c, hop, hreal, _⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  exact ⟨c, fun A => ⟨(hop _ A _).2 inside, (hop _ A _).1.mpr outside⟩,
    hreal (0, false)⟩

example : ∃ c : Coordinates cycles 2,
    c (0, false) ⟨(0, false), by simp⟩ ≠ c (0, false) ⟨(1, false), inside⟩ := by
  obtain ⟨c, _⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  refine ⟨c, fun h => ?_⟩
  have hv := congrArg (fun w : Neighborhood cycles 2 (0, false) => w.val.1)
    ((c (0, false)).injective h)
  exact (by decide : (0 : ZMod 7) ≠ 1) hv

example (a b : Vertex) (τ σ : WalkLabel 2 2) (hne : τ ≠ σ) :
    ((a, τ) : PowerEdge Vertex 2 2) ≠ (b, σ) := by
  obtain ⟨_, _, _, heq, _⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  exact fun h => hne ((heq a b τ σ).mp h).2

example (a : Vertex) : outgoingCount 2 2 a = 1048576 ∧
    Fintype.card (PowerEdge Vertex 2 2) = 14680064 := by
  obtain ⟨_, _, _, _, _, hc, ht, _⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  constructor
  · simpa using hc a
  · have hv : Fintype.card Vertex = 14 := by simp [Vertex]
    rw [hv] at ht
    exact ht.trans (by norm_num)

example (i : Fin 10) (j : Fin 2) :
    uniformProb (fun τ : WalkLabel 2 2 => (τ i).1 = j ∧ (τ i).2 = 0) = 1 / 4 := by
  obtain ⟨_, _, _, _, _, _, _, hp⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  have h := (hp (by decide)).1 {i} {i} (fun _ => (j, 0))
  norm_num at h
  exact h

example (i : Fin 10) (j : Fin 2) :
    uniformProb (fun τ : WalkLabel 2 2 => (τ i).1 = j) = 1 / 2 ∧
    uniformProb (fun τ : WalkLabel 2 2 => (τ i).2.val = 0) = 1 / 2 := by
  obtain ⟨_, _, _, _, _, _, _, hp⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  have h := (hp (by decide)).2.1 i
  have hj := h.1 j
  have hz := h.2
  norm_num only [Nat.cast_ofNat] at hj hz
  exact ⟨hj, hz⟩

example : uniformProb (fun τ : WalkLabel 2 2 => FirstKill τ 0) = 1 / 2 ∧
    uniformProb (fun τ : WalkLabel 2 2 => FirstKill τ 1) = 1 / 4 ∧
    uniformProb (fun τ : WalkLabel 2 2 => ∀ i, (τ i).2.val ≠ 0) = 1 / 1024 := by
  obtain ⟨_, _, _, _, _, _, _, hp⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  have h := hp (by decide)
  have h0 := h.2.2.1 0
  have h1 := h.2.2.1 1
  have hs := h.2.2.2
  norm_num only [Nat.cast_ofNat, Fin.val_zero, Fin.val_one] at h0 h1 hs
  exact ⟨h0, h1, hs⟩

private def stopNow : WalkLabel 2 2 := fun _ => (0, 0)
private def stopLater : WalkLabel 2 2 := fun i => (0, if i = 1 then 0 else 1)
private def survive : WalkLabel 2 2 := fun _ => (0, 1)

example : ∃ c : Coordinates cycles 2,
    powerHead cycles ((0, false), stopNow) = (1, false) ∧
    powerHead cycles ((0, false), stopLater) = (2, false) ∧
    powerHead cycles ((0, false), survive) = (0, false) ∧
    (∀ A B, powerConstraint cycles c ((0, false), survive) A B) ∧
    (∀ A B, powerConstraint cycles c ((0, false), stopLater) A B ↔
      ∀ i : Fin 10, i.val ≤ 1 →
        localTest cycles (opinion cycles c (0, false) A)
          (opinion cycles c (2, false) B)
          (walkVertex cycles (0, false) stopLater i.val, (stopLater i).1)) := by
  obtain ⟨c, _, _, _, hw, _⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  have hn : FirstKill stopNow 0 := by simp [FirstKill, stopNow]
  have hl : FirstKill stopLater 1 := by
    constructor
    · simp [stopLater]
    · intro i hi
      have he : i ≠ 1 := by intro h; subst i; simp at hi
      simp [stopLater, he]
  have hs : ∀ i : Fin 10, (survive i).2.val ≠ 0 := by simp [survive]
  have hnow := (hw (0, false) stopNow).2.2.2.2 0 hn
  have hlater := (hw (0, false) stopLater).2.2.2.2 1 hl
  have hsurvive := (hw (0, false) survive).2.2.2.1 hs
  have vn : walkVertex cycles (0, false) stopNow 1 = (1, false) := by
    simp [walkVertex, stopNow, cycles, rotate]
  have vl : walkVertex cycles (0, false) stopLater 2 = (2, false) := by
    norm_num [walkVertex, stopLater, cycles, rotate]
  exact ⟨c, hnow.1.trans vn, hlater.1.trans vl, hsurvive.1, hsurvive.2,
    by simpa only [Fin.val_one, vl] using hlater.2⟩

example : killedRun cycles (0, false) (List.ofFn survive) = none ∧
    killedRun cycles (0, false) (List.ofFn stopNow) ≠ none := by
  obtain ⟨_, _, _, _, hw, _⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  constructor
  · apply (hw (0, false) survive).2.2.1.mpr
    simp [survive]
  · intro h
    have hn := (hw (0, false) stopNow).2.2.1.mp h 0
    simp [stopNow] at hn

example : localTest cycles (fun _ => none) (fun _ => some false) ((0, false), 0) := by
  exact Or.inl rfl

example : localTest cycles
    (fun v => if v = (1, false) then none else some false)
    (fun _ => some false) ((0, false), 0) := by
  simp [localTest, cycles, rotate]

example : localTest cycles (fun _ => some false) (fun _ => none) ((0, false), 0) := by
  exact Or.inr (Or.inr (Or.inl rfl))

example : localTest cycles (fun _ => some false)
    (fun v => if v = (1, false) then none else some false) ((0, false), 0) := by
  simp [localTest, cycles, rotate]

example : ¬ localTest cycles (fun _ => some false) (fun _ => some true) ((0, false), 0) := by
  simp [localTest]

example : ¬ localTest cycles (fun _ => some false) (fun _ => some false) ((0, false), 0) := by
  simp [localTest, cycles]

example : localTest cycles
    (fun v => some (decide (v.1 = (1 : ZMod 7))))
    (fun v => some (decide (v.1 = (1 : ZMod 7)))) ((0, false), 0) := by
  simp [localTest, cycles, rotate]
  decide

example : ∃ c : Coordinates cycles 2,
    ¬ powerConstraint cycles c ((0, false), stopNow) (fun _ => false) (fun _ => false) ∧
    ∃ A B : Alphabet Bool 2 2, powerConstraint cycles c ((0, false), stopNow) A B := by
  obtain ⟨c, hop, hreal, _, hw, _⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  have hkill : FirstKill stopNow 0 := by simp [FirstKill, stopNow]
  have hfirst := (hw (0, false) stopNow).2.2.2.2 0 hkill
  have htest (A B : Alphabet Bool 2 2) :
      powerConstraint cycles c ((0, false), stopNow) A B ↔
        localTest cycles (opinion cycles c (0, false) A)
          (opinion cycles c (1, false) B) ((0, false), 0) := by
    have hv : walkVertex cycles (0, false) stopNow 1 = (1, false) := by
      simp [walkVertex, cycles, rotate, stopNow]
    constructor
    · intro h
      have h0 := (hfirst.2 A B).mp h 0 (by simp)
      simpa [walkVertex, stopNow, cycles, rotate] using h0
    · intro h
      apply (hfirst.2 A B).mpr
      intro i hi
      change i.val ≤ 0 at hi
      have hi0 : i = 0 := by
        apply Fin.ext
        change i.val = 0
        omega
      subst i
      simpa [walkVertex, stopNow, cycles, rotate] using h
  have hback : (distanceGraph cycles).edist (1, false) (0, false) ≤ (2 : ℕ∞) := by
    simpa only [SimpleGraph.edist_comm] using inside
  have hrot : (cycles.graph.rot ((0, false), 0)).1 = (1, false) := by
    simp [cycles, rotate]
  refine ⟨c, ?_, ?_⟩
  · have hf0 : opinion cycles c (0, false) (fun _ => false) (0, false) = some false :=
      (hop _ _ _).2 (by simp)
    have hf1 : opinion cycles c (0, false) (fun _ => false) (1, false) = some false :=
      (hop _ _ _).2 inside
    have hb0 : opinion cycles c (1, false) (fun _ => false) (0, false) = some false :=
      (hop _ _ _).2 hback
    have hb1 : opinion cycles c (1, false) (fun _ => false) (1, false) = some false :=
      (hop _ _ _).2 (by simp)
    rw [htest]
    unfold localTest
    simp only [hrot, hf0, hf1, hb0, hb1]
    simp [cycles]
  · let q : Vertex → Bool := fun v => decide (v.1 = 1)
    have q0 : q (0, false) = false := by decide
    have q1 : q (1, false) = true := by decide
    obtain ⟨A, hA⟩ := hreal (0, false) (fun w => q w.val)
    obtain ⟨B, hB⟩ := hreal (1, false) (fun w => q w.val)
    have hA0 : opinion cycles c (0, false) A (0, false) = some false := by
      simpa only [q0] using hA ⟨(0, false), by simp⟩
    have hA1 : opinion cycles c (0, false) A (1, false) = some true := by
      simpa only [q1] using hA ⟨(1, false), inside⟩
    have hB0 : opinion cycles c (1, false) B (0, false) = some false := by
      simpa only [q0] using hB ⟨(0, false), hback⟩
    have hB1 : opinion cycles c (1, false) B (1, false) = some true := by
      simpa only [q1] using hB ⟨(1, false), by simp⟩
    refine ⟨A, B, (htest A B).mpr ?_⟩
    unfold localTest
    simp only [hrot, hA0, hA1, hB0, hB1]
    simp [cycles]

example : uniformProb (fun τ : WalkLabel 2 2 =>
    (∀ i ∈ ({0, 1} : Finset (Fin 10)), (τ i).1 = 1) ∧
    (∀ i ∈ ({1, 2} : Finset (Fin 10)), (τ i).2 = 1)) = 1 / 16 := by
  obtain ⟨_, _, _, _, _, _, _, hp⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  have h := (hp (by decide)).1 {0, 1} {1, 2} (fun _ => (1, 1))
  have hJ : ({0, 1} : Finset (Fin 10)).card = 2 := by decide
  have hS : ({1, 2} : Finset (Fin 10)).card = 2 := by decide
  rw [hJ, hS] at h
  exact h.trans (by norm_num)

example : uniformProb (fun τ : WalkLabel 2 2 => FirstKill τ 9) = 1 / 1024 := by
  obtain ⟨_, _, _, _, _, _, _, hp⟩ := killed_walk_power_wanted 2 2 cycles (by decide)
  have h := (hp (by decide)).2.2.1 9
  exact h.trans (by
    change (1 - (2 : ℚ)⁻¹) ^ 9 * (2 : ℚ)⁻¹ = 1 / 1024
    norm_num)

end CSLibExtTest.TheoryOfComputation.KilledWalkPower
