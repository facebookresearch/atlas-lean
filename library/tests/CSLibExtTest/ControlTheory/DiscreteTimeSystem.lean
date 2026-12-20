/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.DiscreteTimeSystem

/-! # Importer tests for discrete-time trajectories -/

open ControlTheory

private def addSystem : Cslib.FLTS ℕ ℕ := ⟨(· + ·)⟩

private def ramp (n : ℕ) : ℕ := n + 1

private theorem add_step (n : ℕ) :
    trajectory addSystem 5 ramp (n + 1) = trajectory addSystem 5 ramp n + (n + 1) :=
  trajectory_succ addSystem 5 ramp n

private theorem atOne : trajectory addSystem 5 ramp 1 = 6 :=
  (add_step 0).trans (congrArg (· + (0 + 1)) (trajectory_zero addSystem 5 ramp))

private theorem atTwo : trajectory addSystem 5 ramp 2 = 8 :=
  (add_step 1).trans (congrArg (· + (1 + 1)) atOne)

-- Each transition consumes a distinct input, beginning with input zero.
example : trajectory addSystem 5 ramp 3 = 11 :=
  (add_step 2).trans (congrArg (· + (2 + 1)) atTwo)

example : observations addSystem (fun x ↦ 2 * x) 5 ramp 2 = 16 :=
  (observations_apply addSystem (fun x ↦ 2 * x) 5 ramp 2).trans (congrArg (2 * ·) atTwo)

example : trajectory (autonomous Nat.succ) 4 (fun _ ↦ ()) 1 = 5 := by
  rw [trajectory_succ (autonomous Nat.succ) 4 (fun _ ↦ ()) 0]
  simp

example : (addSystem.toLTS.image 5 3 : Set ℕ) = {8} := by
  ext y
  change (5 + 3 = y) ↔ y ∈ ({8} : Set ℕ)
  simp only [Set.mem_singleton_iff, eq_comm]

example : addSystem.toLTS.OmegaExecution (trajectory addSystem 5 ramp) ramp :=
  ((trajectory_iff addSystem 5 ramp _).mpr rfl).2

private def branching : Cslib.LTS Bool Unit :=
  ⟨fun x _ y ↦ y ∈ (if x then {true} else Set.univ : Set Bool)⟩

private def switchOn : ℕ → Bool
  | 0 => false
  | _ + 1 => true

private def unitInputs : Cslib.ωSequence Unit := ⟨fun _ ↦ ()⟩

-- The same initial state and input stream admit two distinct runs.
example : branching.OmegaExecution ⟨fun _ ↦ false⟩ unitInputs ∧
    branching.OmegaExecution switchOn unitInputs ∧ switchOn 0 = false ∧
    (fun _ : ℕ ↦ false) ≠ switchOn := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro n
    simp [branching]
  · intro n
    cases n <;> simp [branching, switchOn]
  · intro h
    have h₁ := congrFun h 1
    contradiction

private def deadEnd : Cslib.LTS Unit Unit := ⟨fun _ _ _ ↦ False⟩

-- No stream can satisfy even the first transition of a dead end.
example (x : ℕ → Unit) : ¬ deadEnd.OmegaExecution x unitInputs := by
  intro h
  exact h 0
