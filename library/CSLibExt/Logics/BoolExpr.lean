/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The formula syntax and evaluation equations are adapted from Lean v4.36.0,
`src/Std/Tactic/BVDecide/Bitblast/BoolExpr/Basic.lean`:
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Kim Morrison
-/

module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

/-! # Boolean formulas with arbitrary atoms

The evaluation of a formula needs only a Boolean value for each atom. The binary gates
use `Std.Tactic.BVDecide.Gate`; the atoms need not be bit-vector predicates. In particular,
a transition formula can distinguish source-state variables from target-state variables
by taking a sum of their index types.
-/

@[expose] public section

namespace Cslib

open Std.Tactic.BVDecide (Gate)

/-- Propositional syntax over a type `α` of atoms, with binary gates and a conditional. -/
inductive BoolExpr (α : Type) where
  /-- A variable whose Boolean value is supplied by the assignment. -/
  | literal (atom : α)
  /-- A truth value independent of the assignment. -/
  | const (value : Bool)
  /-- The complement of a subformula. -/
  | not (arg : BoolExpr α)
  /-- Apply a binary gate to two subformulas. -/
  | gate (op : Gate) (left right : BoolExpr α)
  /-- Select a branch using the truth value of the condition. -/
  | ite (condition yes no : BoolExpr α)
  deriving DecidableEq, Hashable

namespace BoolExpr

variable {α : Type}

/-- Evaluate all variables using `assignment` and interpret each connective as its Boolean
operation. -/
def eval (assignment : α → Bool) (formula : BoolExpr α) : Bool :=
  match formula with
  | .literal atom => assignment atom
  | .const value => value
  | .not arg => !(eval assignment arg)
  | .gate op left right => op.eval (eval assignment left) (eval assignment right)
  | .ite condition yes no =>
    bif eval assignment condition then eval assignment yes else eval assignment no

@[simp] theorem eval_literal (a : α → Bool) (x : α) : (.literal x : BoolExpr α).eval a = a x := rfl

@[simp] theorem eval_const (a : α → Bool) (b : Bool) : (.const b : BoolExpr α).eval a = b := rfl

@[simp] theorem eval_not (a : α → Bool) (x : BoolExpr α) : (.not x : BoolExpr α).eval a = !x.eval a :=
  rfl

@[simp] theorem eval_gate (a : α → Bool) (g : Gate) (x y : BoolExpr α) :
    (.gate g x y : BoolExpr α).eval a = g.eval (x.eval a) (y.eval a) := rfl

@[simp] theorem eval_ite (a : α → Bool) (c x y : BoolExpr α) :
    (.ite c x y : BoolExpr α).eval a = (bif c.eval a then x.eval a else y.eval a) := rfl

/-- An assignment satisfies a formula if evaluation under that assignment returns true. -/
def Sat (assignment : α → Bool) (formula : BoolExpr α) : Prop := formula.eval assignment = true

end BoolExpr
end Cslib
