/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.ZeroTestTwoCounterMachine
import Mathlib.Data.Fintype.Basic

/-!
# Tests for `CSLibExt.Computability.Machines.ZeroTestTwoCounterMachine`

A machine with the states `false` (initial) and `true` and the single transition
`(false, inc(1), true)` is deterministic and halts. A machine whose only transition decrements an
empty counter halts at once. A zero test of an empty counter is a step. A machine that loops on an
increment at its initial state has an infinite computation and does not halt.
-/

namespace CSLibExtTest.Computability.Machines.ZeroTestTwoCounterMachine

open Cslib Cslib.ZeroTestTwoCounterMachine Cslib.CounterMachine

/-- The first test machine: one increment of the first counter, from `false` to `true`. -/
private def M₀ : CounterMachine Bool 2 where
  init := false
  terminal := {true}
  instr q := if q then ∅ else {(.inc 0, true)}
  instr_nonempty q hq := by cases q <;> simp_all
  instr_terminal q hq := by simp_all

example : Deterministic M₀ := by
  intro q
  cases q
  · exact Or.inr (Or.inl ⟨0, true, by simp [M₀]⟩)
  · exact Or.inl (by simp [M₀])

/-- The computation of the first test machine: the initial configuration, then state `true` with
the first counter at one. -/
private def run₀ : ℕ → Configuration Bool 2
  | 0 => initConfig M₀
  | _ + 1 => (true, Function.update (fun _ => 0) 0 1)

example : Halts M₀ := by
  refine ⟨1, run₀, rfl, fun i hi => ?_, fun c => ?_⟩
  · obtain rfl : i = 0 := by omega
    exact ⟨.inc 0, by simp [M₀, run₀, initConfig], by simp [run₀, initConfig, M₀]⟩
  · -- in state `true` there is no transition
    rintro ⟨γ, hγ, -⟩
    simp [M₀, run₀] at hγ

/-- The second test machine: its only transition decrements the first counter. -/
private def M₁ : CounterMachine Bool 2 where
  init := false
  terminal := {true}
  instr q := if q then ∅ else {(.dec 0, true)}
  instr_nonempty q hq := by cases q <;> simp_all
  instr_terminal q hq := by simp_all

example : Halts M₁ := by
  refine ⟨0, fun _ => initConfig M₁, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
  -- the decrement of the empty first counter has no successor
  rintro c ⟨γ, hγ, hstep⟩
  simp only [M₁, initConfig] at hγ
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hγ
  obtain ⟨rfl, -⟩ := hγ
  simp [initConfig] at hstep

/-- The third test machine: a zero test of the first counter, from `false` to `true`. -/
private def M₂ : CounterMachine Bool 2 where
  init := false
  terminal := {true}
  instr q := if q then ∅ else {(.test 0, true)}
  instr_nonempty q hq := by cases q <;> simp_all
  instr_terminal q hq := by simp_all

example : Step M₂ (initConfig M₂) (true, fun _ => 0) :=
  ⟨.test 0, by simp [M₂, initConfig], rfl, rfl⟩

/-- The fourth test machine: it loops on an increment of the first counter at its initial state
`false`. -/
private def M₃ : CounterMachine Bool 2 where
  init := false
  terminal := {true}
  instr q := if q then ∅ else {(.inc 0, false)}
  instr_nonempty q hq := by cases q <;> simp_all
  instr_terminal q hq := by simp_all

/-- The infinite computation of the fourth test machine: the first counter counts the steps. -/
private def run₃ (i : ℕ) : Configuration Bool 2 :=
  (false, Function.update (fun _ => 0) 0 i)

example : IsInfiniteComputation M₃ run₃ := by
  constructor
  · simp [run₃, initConfig, M₃]
  · intro i
    exact ⟨.inc 0, by simp [M₃, run₃], by simp [run₃]⟩

example : ¬ Halts M₃ := by
  rintro ⟨n, f, h0, hsteps, hlast⟩
  -- the run never leaves the state `false`, where the increment loop always has a successor
  have hstate : ∀ i ≤ n, (f i).1 = false := by
    intro i hi
    induction i with
    | zero => simp [h0, initConfig, M₃]
    | succ k ih =>
      obtain ⟨γ, hγ, -⟩ := hsteps k (by omega)
      rw [ih (by omega)] at hγ
      simp only [M₃, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hγ
      exact hγ.2
  refine hlast (false, Function.update (f n).2 0 ((f n).2 0 + 1)) ⟨.inc 0, ?_, rfl⟩
  rw [hstate n le_rfl]
  simp [M₃]

end CSLibExtTest.Computability.Machines.ZeroTestTwoCounterMachine
