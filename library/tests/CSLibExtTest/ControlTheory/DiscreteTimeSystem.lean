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

private def flipOn (p : Bool × Bool) : Bool := if p.2 then !p.1 else p.1

private def pulse : ℕ → Bool
  | 0 => true
  | _ + 1 => false

private def pulseSystem : Cslib.FLTS Bool Bool := ⟨Function.curry flipOn⟩

private def pulsePost (p : Bool × Bool) : Set Bool :=
  if p.2 then Set.univ else if p.1 then ∅ else {false}

private def pulseRelation : Cslib.LTS Bool Bool := ⟨fun s u t ↦ t ∈ pulsePost (s, u)⟩

private def readout (x : Bool) : Option Nat := if x then some 7 else none

-- The first input flips the state and the second input does not. The readout has
-- its own type and reads the current state at both time zero and time one.
example :
    trajectory pulseSystem false pulse 1 = true ∧ trajectory pulseSystem false pulse 2 = true ∧
    observations pulseSystem readout false pulse 0 = none ∧
    observations pulseSystem readout false pulse 1 = some 7 := by
  have h := discreteTimeSystem_spec (Y := Option Nat) flipOn pulsePost false pulse
    (trajectory pulseSystem false pulse)
  have hr := h.1.mpr rfl
  have h₁ : trajectory pulseSystem false pulse 1 = true := by
    simpa [flipOn, pulse, hr.1] using hr.2 0
  have h₂ : trajectory pulseSystem false pulse 2 = true := by
    simpa [flipOn, pulse, h₁] using hr.2 1
  have ho := (h.2.2.2.2 readout).1
  exact ⟨h₁, h₂, (congrFun ho 0).trans (congrArg readout hr.1),
    (congrFun ho 1).trans (congrArg readout h₁)⟩

-- Satisfying every update equation does not let a stream start at the wrong state.
example : ¬ ((trajectory pulseSystem true pulse) 0 = false ∧
    ∀ k, trajectory pulseSystem true pulse (k + 1) =
      flipOn (trajectory pulseSystem true pulse k, pulse k)) := by
  intro h
  have he := (discreteTimeSystem_spec (Y := Option Nat) flipOn pulsePost false pulse
    (trajectory pulseSystem true pulse)).1.mp h
  have h₀ := congrFun he 0
  simp only [trajectory_zero] at h₀
  contradiction

-- The singleton-input special case actually applies the update on each transition.
example : trajectory (autonomous Bool.not) false (fun _ ↦ ()) 1 = true ∧
    trajectory (autonomous Bool.not) false (fun _ ↦ ()) 2 = false := by
  have h := (discreteTimeSystem_spec (Y := Option Nat) flipOn pulsePost false pulse switchOn).2.1
  exact ⟨h Bool.not (fun _ ↦ ()) 1, h Bool.not (fun _ ↦ ()) 2⟩

-- There are two successors for a true input, but none from true on a false input.
example : pulseRelation.image false true = Set.univ ∧ pulseRelation.image true false = ∅ := by
  have h := (discreteTimeSystem_spec (Y := Option Nat) flipOn pulsePost false pulse switchOn).2.2.1
  exact ⟨h false true, h true false⟩

private def alwaysOff (_ : ℕ) : Bool := false

private def alwaysOn (_ : ℕ) : Bool := true

-- Both streams are legal with an all-true input. With a single pulse, the all-false
-- stream still runs, but the switched-on stream gets stuck on the second transition.
example :
    pulseRelation.OmegaExecution alwaysOff alwaysOn ∧
    pulseRelation.OmegaExecution switchOn alwaysOn ∧
    pulseRelation.OmegaExecution alwaysOff pulse ∧
    ¬ pulseRelation.OmegaExecution switchOn pulse := by
  have h (input x : ℕ → Bool) :=
    (discreteTimeSystem_spec (Y := Option Nat) flipOn pulsePost false input x).2.2.2.1
  refine ⟨((h alwaysOn alwaysOff).mpr ⟨rfl, fun k ↦ by simp [pulsePost, alwaysOn]⟩).2,
    ((h alwaysOn switchOn).mpr ⟨rfl, fun k ↦ by simp [pulsePost, alwaysOn]⟩).2,
    ((h pulse alwaysOff).mpr ⟨rfl, ?_⟩).2, ?_⟩
  · intro k
    cases k <;> simp [pulsePost, pulse, alwaysOff]
  · intro hx
    have hn := ((h pulse switchOn).mp ⟨rfl, hx⟩).2 1
    simp [switchOn, pulsePost, pulse] at hn

-- Choosing an observation map for a nondeterministic run leaves its state stream unchanged.
example : (∀ k : ℕ, (readout ∘ switchOn) k = readout (switchOn k)) ∧
    (readout ∘ switchOn) 0 = none ∧ (readout ∘ switchOn) 1 = some 7 := by
  have h := (discreteTimeSystem_spec (Y := Option Nat) flipOn pulsePost false
    (fun _ ↦ true) switchOn).2.2.2.2 readout
  exact ⟨(h.2 _).mpr rfl, rfl, rfl⟩

-- Importers can use the whole characterization over arbitrary, unstructured types.
example {A B C : Type*} (f : A × B → A) (post : A × B → Set A)
    (a : A) (input : ℕ → B) (x : ℕ → A) (read : A → C) :
    observations ⟨Function.curry f⟩ read a input =
      read ∘ trajectory ⟨Function.curry f⟩ a input :=
  ((discreteTimeSystem_spec f post a input x).2.2.2.2 read).1
