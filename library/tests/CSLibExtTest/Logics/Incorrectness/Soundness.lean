/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Incorrectness.Soundness

/-!
# Tests for soundness of incorrectness logic
-/

open IncorrectnessLogic

variable {Var Val : Type*}

-- An error in an iteration is reachable, but never at power zero.
example (τ : State Var Val) :
    ∃ n, power (Command.error : Command Var Val).denote (n + 1) .er τ τ := by
  let p : Assertion Var Val := {τ}
  have h : Derivable p (.star .error) .er p :=
    .starStep (.seq (.starZero p .error) (.errorEr p))
  obtain ⟨σ, hp, n, hr⟩ := derivable_sound p _ .er p h τ rfl
  have heq : σ = τ := hp
  subst σ
  cases n with
  | zero => exact nomatch hr.1
  | succ n => exact ⟨n, hr⟩

-- Recover an old value for an assignment that reads its own target.
private def increment : Expr Bool Nat := .app 1 (fun vs => vs 0 + 1) (fun _ => .var false)

example (τ : State Bool Nat) (hτ : τ false = 1) :
    ∃ σ : State Bool Nat, σ false = 0 ∧ (Command.assign false increment).denote .ok σ τ := by
  let p : Assertion Bool Nat := {s | s false = 0}
  have hp : Fresh p true := by
    intro s v
    change (update s true v false = 0) ↔ s false = 0
    simp [update]
  have he : true ∉ increment.freeVars := by
    rintro ⟨_, h⟩
    exact Bool.noConfusion (show true = false from h)
  apply derivable_sound p _ .ok _ (.assignOk p false true increment (by decide) hp he) τ
  refine ⟨0, ?_, ?_⟩
  · change update (update τ true 0) false ((update τ true 0) true) false = 0
    simp [update]
  · simp [increment, Expr.eval, update, hτ]

-- A nondeterministic write to a local variable still admits the original outer value.
example (x y : Var) (hxy : x ≠ y) (τ : State Var Val) :
    ∃ σ : State Var Val, σ x = τ x ∧ (Command.localVar x (.nondet x)).denote .ok σ τ := by
  classical
  let p : Assertion Var Val := {s | s x = τ x}
  have hp : Fresh p y := by
    intro s v
    change (update s y v x = τ x) ↔ s x = τ x
    simp [update, hxy]
  have body : Derivable p ((Command.nondet x).rename (swap x y)) .ok (existsVar y p) := by
    simpa [Command.rename, swap] using Derivable.nondetOk p y
  have h := Derivable.localVar x y hp (C := .nondet x) (fun he => hxy he.symm) body
  apply derivable_sound p _ .ok _ h τ
  refine ⟨τ y, τ y, ?_⟩
  change update (update τ y (τ y)) y (τ y) x = τ x
  simp [update]
