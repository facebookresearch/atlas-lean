/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Solver
public import CSLibExtTest.Languages.LambdaCalculus.ZeroCFA.ConstraintsTests

@[expose] public section

/-!
# Client tests for the cubic algorithm

On the higher-order example of *Static Program Analysis* §9.1, the cubic algorithm returns the
book's table at all 17 constraint variables, and the correctness theorem turns the table into the
least solution. A short list of constraints that no program generates checks the general class:
its least solution is computed, a strictly larger assignment is a solution but not the least one,
and an assignment that misses a forced token is not a solution. Three orders of the same three
constraints give the same result: a conditional inclusion stored before its token arrives, one
that fires at once, and an edge added after its source already holds a token. An inclusion cycle
terminates and a self-inclusion adds no edge. The worklist is empty after every constraint in
these runs. The type of every public declaration is pinned. Every computation is checked by the
kernel.
-/

namespace Cslib.Languages.LambdaCalculus.ZeroCFA.SolverTests

open Cslib.Languages.LambdaCalculus.ZeroCFA
open Cslib.Languages.LambdaCalculus.ZeroCFA.ConstraintsTests (Nm spa spaTable asSets holdsB
  isSolution_of_check)

universe u v

/-! ### Signatures -/

example {T : Type u} {V : Type v} (t : T) (x y z : V) :
    (Constraint.mem t x).vars = [x] ∧ (Constraint.cond t x y z).vars = [x, y, z] :=
  ⟨rfl, rfl⟩

example {T : Type u} {V : Type v} :
    (SolverState.mk : (V → List T) → (V → List V) → (V → T → List (V × V)) → List (T × V) →
      SolverState T V) = SolverState.mk :=
  rfl

example {T : Type u} {V : Type v} :
    (SolverState.init : SolverState T V) = ⟨fun _ => [], fun _ => [], fun _ _ => [], []⟩ :=
  rfl

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (t : T) (x : V)
    (s : SolverState T V) :
    s.addToken t x = if t ∈ s.sol x then s
      else { s with sol := Function.update s.sol x (t :: s.sol x), work := (t, x) :: s.work } :=
  rfl

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (x y : V)
    (s : SolverState T V) :
    s.addEdge x y = if x ≠ y ∧ y ∉ s.succ x then
      (s.sol x).foldl (fun s' t => s'.addToken t y)
        { s with succ := Function.update s.succ x (y :: s.succ x) }
      else s :=
  rfl

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (t : T) (x : V)
    (s : SolverState T V) :
    s.propagateStep t x = (((s.cond x t).foldl (fun s' p => s'.addEdge p.1 p.2) s).succ x).foldl
      (fun s'' y => s''.addToken t y) ((s.cond x t).foldl (fun s' p => s'.addEdge p.1 p.2) s) :=
  rfl

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (s : SolverState T V) :
    s.propagate 0 = s :=
  rfl

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (n : ℕ) (sol : V → List T)
    (succ : V → List V) (cond : V → T → List (V × V)) (t : T) (x : V) (w : List (T × V)) :
    SolverState.propagate (n + 1) ⟨sol, succ, cond, []⟩ = ⟨sol, succ, cond, []⟩ ∧
      SolverState.propagate (n + 1) ⟨sol, succ, cond, (t, x) :: w⟩ =
        SolverState.propagate n ((⟨sol, succ, cond, w⟩ : SolverState T V).propagateStep t x) :=
  ⟨rfl, rfl⟩

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (n : ℕ) (s : SolverState T V)
    (t : T) (x y z : V) :
    s.process n (.mem t x) = (s.addToken t x).propagate n ∧
      s.process n (.cond t x y z) = if t ∈ s.sol x then (s.addEdge y z).propagate n
        else { s with
          cond := Function.update s.cond x
            (Function.update (s.cond x) t ((y, z) :: s.cond x t)) } :=
  ⟨rfl, rfl⟩

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (n : ℕ)
    (cs : List (Constraint T V)) :
    SolverState.run n cs = cs.foldl (SolverState.process n) SolverState.init :=
  rfl

example {T : Type u} {V : Type v} (cs : List (Constraint T V)) :
    fuel cs = cs.length * (cs.flatMap Constraint.vars).length :=
  rfl

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (cs : List (Constraint T V)) :
    solve cs = (SolverState.run (fuel cs) cs).sol :=
  rfl

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (cs : List (Constraint T V))
    (k : ℕ) : (SolverState.run (fuel cs) (cs.take k)).work = [] :=
  work_run_take_eq_nil cs k

example {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (cs : List (Constraint T V))
    (x : V) : {t | t ∈ solve cs x} = leastSolution cs x :=
  solve_spec cs x

example {Var : Type u} {Lab : Type v} [DecidableEq Var] [DecidableEq Lab] (P : Tm Var Lab)
    (w : Tok Var Lab) : {l | l ∈ solve (constraints P) w} = leastSolution (constraints P) w :=
  solve_constraints P w

/-! ### T2b: the higher-order example -/

/-- The 17 constraint variables of the example: the variables of its seven names and of its seven
abstractions and three applications. -/
def spaVars : List (Tok Nm ℕ) :=
  [.var .s, .var .z, .var .n, .var .t, .var .e, .var .r, .var .p, .node 1, .node 2, .node 3,
    .node 4, .node 5, .node 8, .node 9, .node 10, .node 12, .node 13]

/-- The 17 variables are exactly the variables that the constraints of the example mention. -/
example : (∀ w ∈ (constraints spa).flatMap Constraint.vars, w ∈ spaVars) ∧
    ∀ w ∈ spaVars, w ∈ (constraints spa).flatMap Constraint.vars := by
  decide +kernel

/-- The algorithm returns the book's table at all 17 variables. -/
theorem solve_spa : ∀ w ∈ spaVars, solve (constraints spa) w = spaTable w := by
  decide +kernel

/-- Through the correctness theorem, the book's table is the least solution at all 17
variables. -/
example : ∀ w ∈ spaVars, leastSolution (constraints spa) w = asSets spaTable w := by
  intro w hw
  rw [← solve_constraints, solve_spa w hw]
  rfl

/-- The worklist is empty after every constraint of the example. -/
example : ∀ k ≤ (constraints spa).length,
    (SolverState.run (fuel (constraints spa)) ((constraints spa).take k)).work = [] := by
  decide +kernel

/-! ### T7: the general class -/

/-- Variables standing for `x`, `y` and `z`. -/
abbrev vx : Tok Nm ℕ := .var .a

/-- The variable `y`. -/
abbrev vy : Tok Nm ℕ := .var .b

/-- The variable `z`. -/
abbrev vz : Tok Nm ℕ := .var .c

/-- `1 ∈ x`, `1 ∈ x ⟹ y ⊆ z`, `3 ∈ y` and `3 ∈ y ⟹ x ⊆ z`, generated by no program. -/
def cs7 : List (Constraint ℕ (Tok Nm ℕ)) :=
  [.mem 1 vx, .cond 1 vx vy vz, .mem 3 vy, .cond 3 vy vx vz]

/-- The algorithm finds `x = {1}`, `y = {3}` and `z = {1, 3}`. -/
theorem solve_cs7 : solve cs7 vx = [1] ∧ solve cs7 vy = [3] ∧ solve cs7 vz = [1, 3] := by
  decide +kernel

/-- Through the correctness theorem, the least solution at `z` is `{1, 3}`. -/
example : leastSolution cs7 vz = {1, 3} := by
  rw [← solve_spec, solve_cs7.2.2]
  ext t
  simp

/-- The least solution with `5` added to `z`. -/
def tau7Larger : Tok Nm ℕ → List ℕ := fun w => if w = vz then [1, 3, 5] else solve cs7 w

/-- A strictly larger assignment is a solution, and it is not the least solution. -/
example : IsSolution cs7 (asSets tau7Larger) ∧ asSets tau7Larger ≠ leastSolution cs7 := by
  refine ⟨isSolution_of_check tau7Larger cs7 (by decide +kernel), fun h => ?_⟩
  have h5 : (5 : ℕ) ∈ leastSolution cs7 vz := by
    rw [← h]
    show 5 ∈ tau7Larger vz
    decide +kernel
  rw [← solve_spec, solve_cs7.2.2] at h5
  simp at h5

/-- The least solution without the token `1` at `z`. -/
def tau7Missing : Tok Nm ℕ → List ℕ := fun w => if w = vz then [3] else solve cs7 w

/-- An assignment that misses the token `1`, forced into `z` by `3 ∈ y ⟹ x ⊆ z`, is not a
solution. -/
example : ¬ IsSolution cs7 (asSets tau7Missing) := by
  intro h
  have hz : (1 : ℕ) ∈ asSets tau7Missing vz :=
    h (.cond 3 vy vx vz) (by decide) (by show 3 ∈ tau7Missing vy; decide +kernel)
      (by show 1 ∈ tau7Missing vx; decide +kernel)
  revert hz
  show 1 ∉ tau7Missing vz
  decide +kernel

/-! ### T8: the order of the constraints -/

/-- `1 ∈ x ⟹ y ⊆ z` before `1 ∈ x`: the inclusion is stored and fires when `1` arrives. -/
def csPending : List (Constraint ℕ (Tok Nm ℕ)) := [.cond 1 vx vy vz, .mem 1 vx, .mem 2 vy]

/-- `1 ∈ x ⟹ y ⊆ z` after `1 ∈ x`: the inclusion fires at once. -/
def csImmediate : List (Constraint ℕ (Tok Nm ℕ)) := [.mem 1 vx, .cond 1 vx vy vz, .mem 2 vy]

/-- The edge `y → z` is added after `y` already holds `2`, so adding it copies `2` into `z`. -/
def csCopy : List (Constraint ℕ (Tok Nm ℕ)) := [.mem 2 vy, .mem 1 vx, .cond 1 vx vy vz]

/-- Before `1` arrives, the first order stores the pending pair `(y, z)` for `x` and `1`; in the
second order the inclusion adds the edge `y → z` at once. -/
example : (SolverState.run (fuel csPending) (csPending.take 1)).cond vx 1 = [(vy, vz)] ∧
    (SolverState.run (fuel csImmediate) (csImmediate.take 2)).succ vy = [vz] := by
  decide +kernel

/-- The three orders give the same result, with `2 ∈ z`. -/
example : (∀ w ∈ [vx, vy, vz], solve csPending w = solve csImmediate w ∧
      solve csCopy w = solve csImmediate w) ∧ solve csImmediate vz = [2] := by
  decide +kernel

/-- Processing the constraints of the example in reverse order gives the same result at all 17
variables. -/
example : ∀ w ∈ spaVars, solve (constraints spa).reverse w = solve (constraints spa) w := by
  decide +kernel

/-! ### T9: an inclusion cycle and a self-inclusion -/

/-- `1 ∈ x`, the cycle `y ⊆ z` and `z ⊆ y` and the self-inclusion `x ⊆ x`, all under `1 ∈ x`,
and `2 ∈ y`. -/
def cs9 : List (Constraint ℕ (Tok Nm ℕ)) :=
  [.mem 1 vx, .cond 1 vx vy vz, .cond 1 vx vz vy, .cond 1 vx vx vx, .mem 2 vy]

/-- The run terminates with `2` in both variables of the cycle, the cycle's two edges present and
no edge from `x` to itself; the worklist is empty after every constraint. -/
example : solve cs9 vx = [1] ∧ solve cs9 vy = [2] ∧ solve cs9 vz = [2] ∧
    (SolverState.run (fuel cs9) cs9).succ vy = [vz] ∧
    (SolverState.run (fuel cs9) cs9).succ vz = [vy] ∧
    (SolverState.run (fuel cs9) cs9).succ vx = [] ∧
    ∀ k ≤ cs9.length, (SolverState.run (fuel cs9) (cs9.take k)).work = [] := by
  decide +kernel

end Cslib.Languages.LambdaCalculus.ZeroCFA.SolverTests
