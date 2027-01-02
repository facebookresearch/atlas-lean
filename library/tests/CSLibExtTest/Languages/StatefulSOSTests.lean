/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StatefulSOS

/-! Concrete tests of a stateful SOS table with two constants and one binary symbol. -/

set_option autoImplicit false

open FirstOrder Cslib.Languages.StatefulSOS

namespace StatefulSOSTests

private inductive Symbol : ℕ → Type
  | halt : Symbol 0
  | delay : Symbol 0
  | pair : Symbol 2

private def sig : Language where
  Functions := Symbol
  Relations := fun _ ↦ Empty

private def halt : Program sig := .func Symbol.halt Fin.elim0
private def delay : Program sig := .func Symbol.delay Fin.elim0
private def pair (p q : Program sig) : Program sig :=
  .func Symbol.pair (fun i ↦ if i = 0 then p else q)

private def spec : Specification sig ℕ where
  rule {n} (f : Symbol n) t :=
    match n, f, t with
    | _, .halt, t => (t.1 + 1, none)
    | _, .delay, t => (t.1 + 2, some (.func Symbol.halt Fin.elim0))
    | _, .pair, t =>
      let state := 10 * (t.2 0).1 + (t.2 1).1
      if h : (t.2 1).2 = true then (state, some (.var (.inr ⟨1, h⟩)))
      else (state, some (.var (.inl 0)))

example : spec.step 4 halt = (5, none) := rfl

example : spec.step 4 delay = (6, some halt) := by
  simp [spec, halt, delay, Specification.step, Specification.applyRule,
    triggerOfResults, Language.Term.subst]
  congr 1
  funext i
  exact i.elim0

-- The two arguments start at 4. The right continuation is halt, not delay.
example : spec.step 4 (pair halt delay) = (56, some halt) := by
  simp [spec, halt, delay, pair, Specification.step, Specification.applyRule,
    triggerOfResults, Language.Term.subst]
  congr 1
  funext i
  exact i.elim0

-- With a stopped right argument the rule returns the original left argument.
example : spec.step 4 (pair delay halt) = (65, some delay) := rfl

example : spec.opSem.Step (4, some (pair halt halt)) (55, some halt) :=
  (spec.opSem_step_iff _ _ _).2 rfl

-- A table entry can be inspected independently of any child execution.
private def trigger : Trigger ℕ 2 := (4, fun _ ↦ (0, false))

example : trigger.premise sig 1 = (4, .var (.inl 1), 0, none) := rfl

example : (spec.conclusion Symbol.pair trigger).2.2 = (0, some (.var (.inl 0))) := rfl

end StatefulSOSTests
