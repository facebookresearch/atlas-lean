/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Databases.DownwardAlgebra

/-! # Tests for the one-symbol Downward Algebra -/

namespace CSLibExtTest.Databases.DownwardAlgebra

open Cslib.Databases.DownwardAlgebra

private def J : SetRel (Fin 3) (Fin 3) := {(0, 0), (0, 1), (1, 2)}

-- Only the edge from one to two survives subtraction of the two-step relation.
private def residual : Expr := .diff .rel (.comp .rel .rel)

example : (1, 2) ∈ residual.eval J ∧ (0, 1) ∉ residual.eval J := by
  simp [residual, Expr.eval, J, SetRel.mem_comp]

-- Starting with R gives the path from zero to two via one. Reversing the
-- operands would have to start with a residual edge from zero.
example : (0, 2) ∈ (Expr.comp .rel residual).eval J ∧
    (0, 2) ∉ (Expr.comp residual .rel).eval J := by
  simp [residual, Expr.eval, J, SetRel.mem_comp]

example : (0, 2) ∈ (Expr.union residual (.comp .rel .rel)).eval J := by
  simp [residual, Expr.eval, J, SetRel.mem_comp]

example : (1, 2) ∈ residual.toTerm.eval (fun _ => J) := by
  rw [Expr.eval_toTerm]
  simp [residual, Expr.eval, J, SetRel.mem_comp]

private def next : SetRel ℕ ℕ := {p | p.2 = p.1 + 1}

private theorem twoSteps : (3, 5) ∈ (Expr.comp .rel .rel).eval next :=
  SetRel.prodMk_mem_comp (R := next) (S := next) (b := 4) rfl rfl

example : 3 ∈ next.dom ∧ 5 ∈ next.cod := (Expr.comp .rel .rel).endpoints twoSteps

end CSLibExtTest.Databases.DownwardAlgebra
