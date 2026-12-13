/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.AckermannReduction

/-!
# Tests for Ackermann's reduction

The signature has two unary symbols `f` and `g` and one variable `x`. For `f(g(x)) = f(x)` the
tests check the application subterms (both `f` occurrences and the inner `g`), flattening, and
the exact list of functional-consistency constraints: one for each ordered pair of `f`
applications, including the implication from `g(x) = x` to equal `f` results, the `g`
self-pair, and none for a pair of an `f` and a `g` application. An application-free formula
has no constraints, and their empty conjunction holds. Truth of a formula follows the term
evaluation of `FirstOrder.Language.Term.realize`, and the conjunction connectives mean what
they say.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open Cslib.Logic.Ackermann

namespace CSLibExtTest.Logics.FirstOrder.AckermannReduction

/-- Function symbols: two unary symbols `f` and `g`. -/
private inductive Sym : ℕ → Type
  | f : Sym 1
  | g : Sym 1
  deriving DecidableEq

private abbrev lang : Language.{0, 0} where
  Functions := Sym
  Relations _ := Empty

private noncomputable instance (n : ℕ) : DecidableEq (lang.Functions n) := inferInstanceAs (DecidableEq (Sym n))

private def x : lang.Term Unit := .var ()
private def gx : lang.Term Unit := .func (Sym.g : lang.Functions 1) ![x]
private def fx : lang.Term Unit := .func (Sym.f : lang.Functions 1) ![x]
private def fgx : lang.Term Unit := .func (Sym.f : lang.Functions 1) ![gx]

/-- `f(g(x)) = f(x)`. -/
private def φ : UFFormula lang Unit := .equal fgx fx

/-! ### Application subterms and flattening -/

example : φ.apps = [fgx, gx, fx] := by decide

example : Term.flat x = .inl () ∧ Term.flat gx = .inr gx := ⟨rfl, rfl⟩

example : φ.flat = .equal (.inr fgx) (.inr fx) := rfl

/-! ### Functional-consistency constraints -/

/-- The flattened variable of a term. -/
private abbrev V := Unit ⊕ lang.Term Unit

/-- The five constraints, in the order of the pairs of application subterms: `(f(g(x)),
f(g(x)))`, `(f(g(x)), f(x))`, `(g(x), g(x))`, `(f(x), f(g(x)))` and `(f(x), f(x))`. The pairs
of an `f` and a `g` application give none. -/
example : φ.ackermannConstraints =
    [.imp (EqFormula.conj [.equal (.inr gx : V) (.inr gx)]) (.equal (.inr fgx) (.inr fgx)),
     .imp (EqFormula.conj [.equal (.inr gx : V) (.inl ())]) (.equal (.inr fgx) (.inr fx)),
     .imp (EqFormula.conj [.equal (.inl () : V) (.inl ())]) (.equal (.inr gx) (.inr gx)),
     .imp (EqFormula.conj [.equal (.inl () : V) (.inr gx)]) (.equal (.inr fx) (.inr fgx)),
     .imp (EqFormula.conj [.equal (.inl () : V) (.inl ())]) (.equal (.inr fx) (.inr fx))] := by
  decide

example : ackermannConstraint fgx gx = none := by decide

/-- An application-free formula has no constraints, and their empty conjunction holds. -/
example : (UFFormula.equal x x).ackermannConstraints = [] := by decide

example (v : V → ℕ) :
    (EqFormula.conj (UFFormula.equal x x).ackermannConstraints).Realize v := by
  simp [show (UFFormula.equal x x).ackermannConstraints = [] by decide]

/-! ### Semantics -/

/-- `ℕ` with `f` the successor and `g` doubling. -/
private noncomputable instance natStructure : lang.Structure ℕ where
  funMap {n} s xs := match n, s, xs with
    | _, Sym.f, xs => xs 0 + 1
    | _, Sym.g, xs => 2 * xs 0
  RelMap r _ := (r : Empty).elim

/-- At `x = 3`, `f(g(x)) = 7` and `f(x) = 4`, so `φ` is false; at `x = 0` both are `1`. -/
example : ¬ φ.Realize (fun _ => (3 : ℕ)) ∧ φ.Realize (fun _ => (0 : ℕ)) := by
  refine ⟨?_, ?_⟩
  · show ¬ fgx.realize (fun _ => (3 : ℕ)) = fx.realize (fun _ => 3)
    decide
  · show fgx.realize (fun _ => (0 : ℕ)) = fx.realize (fun _ => 0)
    decide

example (v : V → ℕ) (p q : EqFormula V) :
    (EqFormula.and p q).Realize v ↔ p.Realize v ∧ q.Realize v :=
  EqFormula.realize_and v p q

example (v : V → ℕ) : (EqFormula.equal (.inl ()) (.inr gx) : EqFormula V).Realize v ↔
    v (.inl ()) = v (.inr gx) := Iff.rfl

end CSLibExtTest.Logics.FirstOrder.AckermannReduction
