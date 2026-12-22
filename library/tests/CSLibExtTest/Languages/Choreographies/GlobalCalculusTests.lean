/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.Choreographies.GlobalCalculus

/-!
# Tests of binding and labelled transitions in the global calculus
-/

namespace Cslib.GlobalCalculus.Tests

open Mech

-- An expression reads the indicated local variable. Initially only variable `p` is true at `p`.
private def readVar : Evaluation ℕ Bool where
  eval s x := some (s x)
  bool := Function.Embedding.refl _
  decEq := inferInstance

private def store : GlobalStore ℕ ℕ Bool := fun p x => decide (p = x)

private def send : Term ℕ ℕ ℕ := .com 1 2 7 1 1 .nil

-- Same variable name, different locations. Only the recipient's target changes.
example : store 1 1 = true ∧ store 2 1 = false := by decide
example : (store[(2, 1) := true]) 2 1 = true ∧ (store[(2, 1) := true]) 2 0 = false ∧
    (store[(2, 1) := true]) 3 1 = false := by decide

-- The guard and the sender each consult their own store. Both rules propagate the label,
-- the new store and the continuation of the chosen step.
example : (lts readVar).Tr (store, .cond 1 1 send .nil) (.com 1 2 7)
    (store[(2, 1) := true], .nil) :=
  .ifTrue rfl (.com rfl) trivial

example : Step readVar (store, .cond 2 1 .nil send) (.com 1 2 7)
    (store[(2, 1) := true], .nil) :=
  .ifFalse rfl (.com rfl) trivial

example : (lts readVar).IsTerminal (store, .cond 1 1 .nil .nil) :=
  cond_nil_isTerminal readVar store 1 1

-- The outer session opens at 7. The inner binder still binds its own occurrence.
example : Step readVar (store, .init 1 2 3 (.init 1 3 4
    (.com 1 2 (some none) 1 1 (.com 1 3 none 1 1 .nil)))) (.init 1 2 3 7)
    (store, .init 1 3 4 (.com 1 2 (some 7) 1 1 (.com 1 3 none 1 1 .nil))) :=
  .init (by simp [Term.Fresh])

-- A session used by a sibling or under another binder is not available for allocation.
example : ¬(Label.init 1 2 3 7).Fresh send := by simp [Label.Fresh, send, Term.Fresh]
example : ¬Term.Fresh (X := ℕ) 7 (.init 1 2 3 (.com 1 2 (some 7) 1 1 .nil)) := by
  simp [Term.Fresh]

-- A selected label identifies its own continuation, without a store change.
example : Step readVar (store, .choice 1 2 7 {4, 9} (fun i => if i.val = 9 then send else .nil))
    (.sel 1 2 7 9) (store, send) :=
  .choice ⟨9, by simp⟩

-- Neither kind of binder captures a free name in a substituted process.
example : Term.subst (fun _ : ℕ => Term.com 1 2 7 1 1 (.var 5))
    (.init 1 2 3 (.mu (.par (.var none) (.var (some 0))))) =
    .init 1 2 3 (.mu (.par (.var none) (.com 1 2 (some 7) 1 1 (.var (some 5))))) := rfl

private def loop : Term ℕ ℕ ℕ := .mu (.com 1 2 7 1 1 (.var none))

-- Move on the right by commutativity, unfold recursion, and remove the parallel unit.
example : Step readVar (store, .par .nil loop) (.com 1 2 7) (store[(2, 1) := true], loop) := by
  apply Step.congr (Cong.comm .nil loop) _ (Cong.unit loop)
  exact .par (.congr (.unfold _) (.com rfl) (.refl _)) trivial

end Cslib.GlobalCalculus.Tests
