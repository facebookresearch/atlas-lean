/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.BooleanPCFExceptions

/-!
# Tests for the expressions of Boolean PCF with exceptions

* The exception constructors of `unit` and `bool` give different `raise` expressions.
* An abstraction whose body raises an exception is a value; `raise` and `try` expressions are not
  values.
* The Boolean PCF value `true` stays a value, the error command `fail` does not become one, and the
  Boolean PCF expressions `true` and `false` stay distinct.
-/

namespace Cslib.Languages.LambdaCalculus.BooleanPCFExceptions

open BooleanPCF (Ty)

/-- Raising the exception constructor of `unit` and that of `bool` are different expressions. -/
example (M : Expr) : Expr.raise Ty.unit M ≠ Expr.raise Ty.bool M := fun h => nomatch h

/-- An abstraction whose body raises an exception is a value. -/
example (τ : Ty) (M : Expr) : (Expr.lam (.raise τ M)).IsValue := .lam _

/-- A `raise` expression is not a value. -/
example (τ : Ty) (M : Expr) : ¬(Expr.raise τ M).IsValue := nofun

/-- A `try` expression is not a value. -/
example (M : Expr) (τ : Ty) (N : Expr) : ¬(Expr.tryWith M τ N).IsValue := nofun

/-- The Boolean PCF value `true` is a value of Boolean PCF with exceptions. -/
example : (Expr.ofBase .tt).IsValue := Expr.isValue_ofBase_iff.mpr .tt

/-- The error command `fail` of Boolean PCF is not a value of Boolean PCF with exceptions. -/
example : ¬(Expr.ofBase .fail).IsValue := fun h => nomatch Expr.isValue_ofBase_iff.mp h

/-- The Boolean PCF expressions `true` and `false` give different expressions of Boolean PCF with
exceptions. -/
example : Expr.ofBase .tt ≠ Expr.ofBase .ff := fun h => nomatch Expr.ofBase_injective h

end Cslib.Languages.LambdaCalculus.BooleanPCFExceptions
