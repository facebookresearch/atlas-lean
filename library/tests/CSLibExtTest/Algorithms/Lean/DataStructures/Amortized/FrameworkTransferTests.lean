/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.Amortized.Framework
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Amortized transfer tests

A counter with a nonconstant potential is transferred to a wrapped
state type. The tests check the transferred execution and potential,
and the actual cost, bound, and framework inequality on a
well-formed two-step history.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AmortizedTransferTests

open Amortized

/-- Operations of the test counter: initialization and one increment. -/
inductive CounterOp where
  | init : CounterOp
  | step : CounterOp

/-- A wrapped counter state. -/
structure Wrapped where
  value : ℕ
deriving DecidableEq

/-- `init` has arity `0` and `step` has arity `1`. -/
def counterArity : CounterOp → ℕ
  | .init => 0
  | .step => 1

/-- Counter execution: `init` returns `0`, `step [n]` returns
`n + 1`, and `step` on any other argument list returns `0`. -/
def counterExec : CounterOp → List ℕ → ℕ
  | .init, _ => 0
  | .step, [n] => n + 1
  | .step, _ => 0

/-- Counter cost: `init` costs `0` and `step` costs `1`, independently
of the argument list. -/
def counterCost : CounterOp → ℕ
  | .init => 0
  | .step => 1

/-- Counter amortized bound: `init` has bound `0` and `step` has
bound `2`, independently of the argument list. -/
def counterU : CounterOp → ℝ
  | .init => 0
  | .step => 2

/-- The counter analysis: every state is valid, the potential of `n`
is `(n : ℝ)`, and execution, cost, and bound are `counterExec`,
`counterCost`, and `counterU`. -/
def counter : AmortizedData CounterOp ℕ where
  arity := counterArity
  exec := counterExec
  inv := fun _ => True
  cost := fun f _ => counterCost f
  Phi := fun n => (n : ℝ)
  U := fun f _ => counterU f
  inv_exec := by intro _ _ _ _; trivial
  ppos := by intro s _; exact Nat.cast_nonneg s
  U_bound := by
    intro f ss _ hlen
    cases f with
    | init =>
      have : ss = [] := List.length_eq_zero_iff.mp hlen
      subst this
      simp [counterExec, counterCost, counterU]
    | step =>
      obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp hlen
      simp only [counterExec, counterCost, counterU, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      push_cast
      linarith

/-- Wrapped counter execution: `init` returns `⟨0⟩`, `step [w]`
returns `⟨w.value + 1⟩`, and `step` on any other argument list
returns `⟨0⟩`. -/
def wrappedExec : CounterOp → List Wrapped → Wrapped
  | .init, _ => ⟨0⟩
  | .step, [w] => ⟨w.value + 1⟩
  | .step, _ => ⟨0⟩

/-- Transfer data from the counter to wrapped states, along
`Wrapped.value`, with every wrapped state valid and the counter's
cost and bound. -/
def wrappedTransfer : AmortizedTransfer CounterOp ℕ Wrapped counter where
  exec' := wrappedExec
  inv' := fun _ => True
  cost' := fun f _ => counterCost f
  U' := fun f _ => counterU f
  hom := Wrapped.value
  exec'_hom := by
    intro f ts _ hlen
    cases f with
    | init => rfl
    | step =>
      obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hlen
      rfl
  inv_exec' := by intro _ _ _ _; trivial
  inv_hom := by intro _ _; trivial
  cost'_hom := by intro _ _ _ _; rfl
  U'_hom := by intro _ _ _ _; rfl

/-- The counter analysis transferred to wrapped states. -/
def wrappedCounter : AmortizedData CounterOp Wrapped :=
  amortizedTransfer wrappedTransfer

/-- The two-step history `step (step init)`. -/
def twoSteps : RoseTree CounterOp :=
  .T .step [.T .step [.T .init []]]

example : wrappedCounter.exec .step [⟨2⟩] = ⟨3⟩ := rfl

example : wrappedCounter.Phi ⟨2⟩ = 2 := by
  simp [wrappedCounter, amortizedTransfer, wrappedTransfer, counter]

example : wf wrappedCounter twoSteps := by
  simp [twoSteps, wf, wrappedCounter, amortizedTransfer, counter, counterArity]

example : state wrappedCounter twoSteps = ⟨2⟩ := by
  simp [twoSteps, state, wrappedCounter, amortizedTransfer, wrappedTransfer,
    wrappedExec]

example : cost_sum wrappedCounter twoSteps = 2 := by
  simp [twoSteps, cost_sum, wrappedCounter, amortizedTransfer,
    wrappedTransfer, counterCost]
  norm_num

example : U_sum wrappedCounter twoSteps = 4 := by
  simp [twoSteps, U_sum, wrappedCounter, amortizedTransfer,
    wrappedTransfer, counterU]
  norm_num

example : cost_sum wrappedCounter twoSteps ≤ U_sum wrappedCounter twoSteps :=
  t_sum_le_U_sum wrappedCounter (by
    simp [twoSteps, wf, wrappedCounter, amortizedTransfer, counter, counterArity])

end Cslib.Algorithms.Lean.AmortizedTransferTests
