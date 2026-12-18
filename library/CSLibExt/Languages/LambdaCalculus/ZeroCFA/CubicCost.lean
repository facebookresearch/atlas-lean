/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Solver
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The charged cubic solver for 0-CFA constraints

`CubicCost.run` runs the cubic algorithm for 0-CFA constraint lists with an explicit charge in the
indexed unit-cost model, built from charged versions of the solver's token insertion, edge
insertion, propagation and constraint processing. These definitions were moved unchanged out of
`WantedExt/ComputerScience/ClosureAnalysisCubicCost.lean`, so that proved libraries can use them.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Languages.LambdaCalculus.ZeroCFA

namespace CubicCost

/-- **Charged solver states.** A solver state together with the accumulated charge in the indexed
unit-cost model. Solution and successor lists enumerate sets whose membership tables support
constant-time lookup and insertion; pending lists and the work-list support constant-time cons and
removal. The charge models these operations, rather than Lean's list-membership implementation. -/
abbrev Execution (T V : Type*) := SolverState T V × ℕ

/-- **Charged fold.** `fold step r xs` applies `step` to the solver state and each entry of `xs`
in order, starting from `r`; each entry adds `1` plus the charge that `step` returns. -/
def fold {T V A : Type*} (step : SolverState T V → A → Execution T V)
    (r : Execution T V) (xs : List A) : Execution T V :=
  xs.foldl (fun r a => let q := step r.1 a; (q.1, r.2 + 1 + q.2)) r

/-- **Charged token insertion.** `addToken s t x` returns `s.addToken t x`, which adds `t` to
`x.sol` and `(t, x)` to the work-list unless `t` is already in `x.sol`. The charge is `1` when
`t` is already in `x.sol` (one membership test) and `5` otherwise (the test and the updates of
the membership table, the enumeration and the work-list). -/
def addToken {T V : Type*} [DecidableEq T] [DecidableEq V]
    (s : SolverState T V) (t : T) (x : V) : Execution T V :=
  (s.addToken t x, if t ∈ s.sol x then 1 else 5)

/-- **Charged edge insertion.** `addEdge s x y` tests whether `x ≠ y` and `y` is not yet a
successor of `x`. If so, it adds `y` to the successors of `x`, starting from charge `4`, and
then adds every token of `x.sol` to `y` with `addToken`, charged as a `fold`. Otherwise it
returns `s` with charge `2`. -/
def addEdge {T V : Type*} [DecidableEq T] [DecidableEq V]
    (s : SolverState T V) (x y : V) : Execution T V :=
  if x ≠ y ∧ y ∉ s.succ x then
    fold (fun s t => addToken s t y)
      ({ s with succ := Function.update s.succ x (y :: s.succ x) }, 4) (s.sol x)
  else (s, 2)

/-- **Charged propagation step.** For the pair `(t, x)` removed from the work-list,
`propagateStep s t x` calls `addEdge` for every pending pair `(y, z)` of `x.cond(t)`, starting
from charge `2`, and then adds `t` to every successor of `x` with `addToken`, both charged as
`fold`s. -/
def propagateStep {T V : Type*} [DecidableEq T] [DecidableEq V]
    (s : SolverState T V) (t : T) (x : V) : Execution T V :=
  let r := fold (fun s p => addEdge s p.1 p.2) (s, 2) (s.cond x t)
  fold (fun s y => addToken s t y) r (r.1.succ x)

/-- **Charged propagation with fuel.** `propagate n r` runs at most `n` iterations of the
propagation loop. While the work-list is nonempty and fuel remains, it removes the first pair
`(t, x)`, performs `propagateStep` and adds `3` plus the step's charge. It stops, adding `1`,
when the work-list is empty or the fuel is exhausted; in the second case the work-list may be
nonempty. -/
def propagate {T V : Type*} [DecidableEq T] [DecidableEq V] :
    ℕ → Execution T V → Execution T V
  | 0, r => (r.1, r.2 + 1)
  | n + 1, r =>
    match r.1.work with
    | [] => (r.1, r.2 + 1)
    | (t, x) :: w =>
      let q := propagateStep { r.1 with work := w } t x
      propagate n (q.1, r.2 + 3 + q.2)

/-- **Charged processing of a constraint.** For `mem t x`, `process n s` adds `t` to `x` with
`addToken`, adds `1` and propagates with fuel `n`. For `cond t x y z`, if `t ∈ x.sol`, it calls
`addEdge s y z`, adds `2` and propagates with fuel `n`; otherwise it stores `(y, z)` in
`x.cond(t)` with charge `6`. -/
def process {T V : Type*} [DecidableEq T] [DecidableEq V]
    (n : ℕ) (s : SolverState T V) : Constraint T V → Execution T V
  | .mem t x =>
    let q := addToken s t x
    propagate n (q.1, q.2 + 1)
  | .cond t x y z =>
    if t ∈ s.sol x then
      let q := addEdge s y z
      propagate n (q.1, q.2 + 2)
    else
      ({ s with cond := (Function.update s.cond x
          (Function.update (s.cond x) t ((y, z) :: s.cond x t))) }, 6)

/-- **The tokens mentioned by a constraint list.** The finite set of tokens mentioned by the
input. -/
def tokens {T V : Type*} [DecidableEq T] (cs : List (Constraint T V)) : Finset T :=
  (cs.map fun c => match c with
    | .mem t _ => t
    | .cond t _ _ _ => t).toFinset

/-- **The variables mentioned by a constraint list.** The finite set of variables mentioned by the
input. -/
def vars {T V : Type*} [DecidableEq V] (cs : List (Constraint T V)) : Finset V :=
  (cs.flatMap Constraint.vars).toFinset

/-- **Running the charged solver.** `run cs` processes the constraints of `cs` in order from
`SolverState.init` with `process (fuel cs)`, charged as a `fold`. It starts from the
initialization charge `1 + v * v + 2 * t * v + v`, for the successor table, the solution and
pending-list tables, and variable headers for the input's indexed identifiers, where `t` and
`v` count the tokens and variables of `cs`. At the end it adds `v` plus the total length of
the solution lists of those variables (the final enumeration). The support sets specify
table dimensions; their mathematical construction by `toFinset` is not an executed
preprocessing algorithm. -/
def run {T V : Type*} [DecidableEq T] [DecidableEq V]
    (cs : List (Constraint T V)) : Execution T V :=
  let t := (tokens cs).card
  let v := (vars cs).card
  let r := fold (process (fuel cs)) (SolverState.init, 1 + v * v + 2 * t * v + v) cs
  (r.1, r.2 + v + (vars cs).sum (fun x => (r.1.sol x).length))

end CubicCost

end Cslib.Languages.LambdaCalculus.ZeroCFA
