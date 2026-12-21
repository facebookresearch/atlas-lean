/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.Basic

/-!
# Boolean expressions for symbolic Life circuit execution

Variables name one of the two input streams and its age in 60-generation ticks.
Renaming ages commutes with evaluation for every stream assignment. Expression support
lets local checks enumerate only the variables that occur in a cell's neighbourhood.

## References

* [Myreen and Carneiro, *Verified compilation into Conway's Game of Life*,
  `gol_sim` and `gol_sim_ok`][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife.Symbolic

/-- An input stream identifier and its age. -/
abbrev Variable := Fin 2 × ℕ

/-- An arbitrary assignment to all input stream ages. -/
abbrev Environment := Variable → Bool

/-- Boolean expressions used in the original symbolic simulation. -/
inductive Expr where
  | const (value : Bool)
  | var (name : Variable)
  | neg (arg : Expr)
  | conj (left right : Expr)
  | disj (left right : Expr)
  deriving DecidableEq, Repr

/-- Evaluate an expression against an arbitrary assignment. -/
def Expr.eval (env : Environment) : Expr → Bool
  | .const b => b
  | .var v => env v
  | .neg x => !(x.eval env)
  | .conj x y => x.eval env && y.eval env
  | .disj x y => x.eval env || y.eval env

/-- The finite support of an expression, regardless of the length of its input streams. -/
def Expr.support : Expr → Finset Variable
  | .const _ => ∅
  | .var v => {v}
  | .neg x => x.support
  | .conj x y | .disj x y => x.support ∪ y.support

/-- Evaluation only reads variables in the expression's finite support. -/
theorem Expr.eval_congr (e : Expr) {env env' : Environment}
    (h : ∀ v ∈ e.support, env v = env' v) : e.eval env = e.eval env' := by
  induction e with
  | const b => rfl
  | var v => exact h v (Finset.mem_singleton_self v)
  | neg x ih => simp only [eval, ih h]
  | conj x y ihx ihy =>
    simp only [support, Finset.mem_union] at h
    simp only [eval, ihx (fun v hv => h v (Or.inl hv)), ihy (fun v hv => h v (Or.inr hv))]
  | disj x y ihx ihy =>
    simp only [support, Finset.mem_union] at h
    simp only [eval, ihx (fun v hv => h v (Or.inl hv)), ihy (fun v hv => h v (Or.inr hv))]

/-- Apply a variable renaming to an expression. -/
def Expr.rename (f : Variable → Variable) : Expr → Expr
  | .const b => .const b
  | .var v => .var (f v)
  | .neg x => .neg (x.rename f)
  | .conj x y => .conj (x.rename f) (y.rename f)
  | .disj x y => .disj (x.rename f) (y.rename f)

/-- Renaming is interpreted by precomposing the environment. -/
theorem Expr.eval_rename (e : Expr) (f : Variable → Variable) (env : Environment) :
    (e.rename f).eval env = e.eval (env ∘ f) := by
  induction e <;> simp_all only [rename, eval, Function.comp_apply]

/-- Advance every stream by `k` ticks. -/
def age (k : ℕ) (env : Environment) : Environment := fun v => env (v.1, v.2 + k)

/-- Advancing a stream twice adds the two ages. -/
theorem age_add (k l : ℕ) (env : Environment) : age k (age l env) = age (k + l) env := by
  funext v
  simp only [age, Nat.add_assoc]

/-- Advance every variable age by one tick. -/
def Expr.inc (e : Expr) : Expr := e.rename fun v => (v.1, v.2 + 1)

/-- The end-of-period symbolic age invariant holds for every input stream assignment. -/
theorem Expr.eval_inc (e : Expr) (env : Environment) :
    e.inc.eval env = e.eval (age 1 env) := e.eval_rename _ env

end Cslib.Computability.GameOfLife.Symbolic
