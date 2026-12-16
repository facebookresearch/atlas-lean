/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebraSelections
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for eliminating compound selection conditions

Attributes are `0, 1 : Fin 2` (think `A`, `B`) and values are natural numbers.
* The selection by `¬(A = 1 ∧ ¬(A = B))` is rewritten into atomic selections and differences,
  with the expected shape.
* On a three-tuple relation, the original and the rewritten query have the same value, which
  drops exactly the tuple with `A = 1` and `A ≠ B`.
* The rewritten query has atomic selections and is equivalent to the original one.
-/

@[expose] public section

namespace Cslib.Databases.RelationalAlgebraSelectionsTests

open Cslib.Databases

/-- The tuple with values `a`, `b` on the attributes `0`, `1`. -/
private def tup (a b : ℕ) : Tuple (Fin 2) ℕ := ![some a, some b]

/-- The condition `¬(A = 1 ∧ ¬(A = B))`. -/
def cond : Cond (Fin 2) ℕ := .not (.and (.eqConst 0 1) (.not (.eqAttr 0 1)))

/-- The query `σ_cond(R)`. -/
def q : Expr (Fin 1) (Fin 2) ℕ := .select cond (.rel 0)

/-- The database whose relation `R` is `{(1, 1), (1, 2), (2, 2)}`. -/
def db : Fin 1 → Finset (Tuple (Fin 2) ℕ) := fun _ =>
  {![some 1, some 1], ![some 1, some 2], ![some 2, some 2]}

/-- The rewriting is `R − σ_{A = 1}(R − σ_{A = B}(R))`. -/
example : q.elimSel =
    .diff (.rel 0) (.select (.eqConst 0 1) (.diff (.rel 0) (.select (.eqAttr 0 1) (.rel 0)))) :=
  rfl

/-- Both queries keep `(1, 1)` and `(2, 2)` and drop `(1, 2)`. -/
example : q.eval db = {tup 1 1, tup 2 2} ∧ q.elimSel.eval db = {tup 1 1, tup 2 2} := by
  decide

example : q.elimSel.AtomicSel := Expr.atomicSel_elimSel q

example : Expr.Equiv (fun _ => {0, 1}) q q.elimSel :=
  Expr.equiv_elimSel (S := {0, 1}) (by decide)

end Cslib.Databases.RelationalAlgebraSelectionsTests
