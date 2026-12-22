/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Board

@[expose] public section

/-!
# Extensible game specifications

The rule enums are convenience implementations, not the universe of allowed
rules. A specification supplies arbitrary state, action and result types and
relations. It need not be finite, executable, alternating, deterministic or
score-based. Histories, clocks, agreement and hypothetical-play adjudication
can be represented in its state and transitions.
-/
namespace Go

universe u v w

/-- An environment node represents uncontrolled adjudication/nature choices. -/
inductive Controller where
  | player (color : Color)
  | environment
  deriving DecidableEq, Repr

/-- An infinite play without an imposed interpretation of repetition. -/
structure InfinitePlay (State : Type u) (Action : Type v)
    (Step : State → Action → State → Prop) where
  state : Nat → State
  action : Nat → Action
  legal : ∀ n, Step (state n) (action n) (state (n + 1))

structure GameSpec where
  State : Type u
  Action : Type v
  Result : Type w
  controller : State → Controller
  Step : State → Action → State → Prop
  Terminal : State → Prop
  ResultAt : State → Result → Prop
  /-- Optional rule-specific outcomes for infinite play. No automatic draw. -/
  InfiniteResultAt : InfinitePlay State Action Step → Result → Prop := fun _ _ => False
  /-- An adjudication still in progress is a transition, not a terminal state. -/
  terminal_no_step : ∀ {s m t}, Terminal s → ¬ Step s m t
  result_terminal : ∀ {s o}, ResultAt s o → Terminal s

namespace GameSpec
variable (g : GameSpec.{u, v, w})

/-- Finite legal traces, including action labels and resulting states. -/
inductive Path : g.State → List (g.Action × g.State) → g.State → Prop where
  | nil (s) : Path s [] s
  | cons {s m t moves final} : g.Step s m t → Path t moves final →
      Path s ((m, t) :: moves) final

/-- Invariant arguments do not assume termination or any scoring convention. -/
theorem Path.invariant {s moves t} (path : g.Path s moves t) (I : g.State → Prop)
    (initial : I s)
    (preserved : ∀ {s m t}, I s → g.Step s m t → I t) : I t := by
  revert initial
  induction path with
  | nil => exact id
  | cons step _ ih => intro initial; exact ih (preserved initial step)

/-- Infinite legal executions are available for basic-ko/no-ko and liveness
claims. No automatic draw/termination convention is imposed on them. -/
abbrev InfiniteExecution := InfinitePlay g.State g.Action g.Step

theorem InfiniteExecution.invariant (e : g.InfiniteExecution) (I : g.State → Prop)
    (initial : I (e.state 0))
    (preserved : ∀ {s m t}, I s → g.Step s m t → I t) (n : Nat) : I (e.state n) := by
  induction n with
  | zero => exact initial
  | succ n ih => exact preserved ih (e.legal n)

/-- Executability is optional. A boolean implementation enters formal proofs
only through a correctness theorem about the specification's transition. -/
structure TransitionChecker where
  check : g.State → g.Action → g.State → Bool
  correct : ∀ s m t, check s m t = true ↔ g.Step s m t

/-- Finite action enumeration is an optional interface, not an arena axiom. -/
structure ActionGenerator where
  actions : g.State → List g.Action
  correct : ∀ s m, m ∈ actions s ↔ ∃ t, g.Step s m t

/-- Narrow a transition relation without changing what its terminal results
mean. Winning strategies do not automatically transfer across this operation. -/
def restrict (allowed : g.State → g.Action → g.State → Prop) : GameSpec.{u, v, w} where
  State := g.State
  Action := g.Action
  Result := g.Result
  controller := g.controller
  Step s m t := g.Step s m t ∧ allowed s m t
  Terminal := g.Terminal
  ResultAt := g.ResultAt
  InfiniteResultAt e o := g.InfiniteResultAt
    { state := e.state, action := e.action, legal := fun n => (e.legal n).1 } o
  terminal_no_step := fun h step => g.terminal_no_step h step.1
  result_terminal := g.result_terminal

theorem restricted_path {allowed : g.State → g.Action → g.State → Prop}
    {s moves t} (path : (g.restrict allowed).Path s moves t) : g.Path s moves t := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step.1 ih

end GameSpec
end Go
