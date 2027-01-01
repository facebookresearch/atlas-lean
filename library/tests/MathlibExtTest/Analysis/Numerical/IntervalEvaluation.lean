/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.IntervalEvaluation

open MathlibExt.Analysis.Numerical.Certified.RatInterval

-- A variable evaluates to its interval.
example (I : Fin 2 → NonemptyInterval ℝ) : (Expr.var 0).intervalEval I = some (I 0) := rfl

-- A sum of two variables evaluates to the sum interval.
example (I : Fin 2 → NonemptyInterval ℝ) :
    (Expr.add (.var 0) (.var 1)).intervalEval I =
      some (NonemptyInterval.realArithmetic (I 0) (I 1)).sum := rfl

-- The same variable twice: `x - x` evaluates to `[a - b, b - a]` on `[a, b]`, not to `[0, 0]`.
example (I : Fin 1 → NonemptyInterval ℝ) :
    (Expr.sub (.var 0) (.var 0)).intervalEval I =
      some (NonemptyInterval.realArithmetic (I 0) (I 0)).difference := rfl

-- Division by an interval containing `0` is undefined.
example (I : Fin 2 → NonemptyInterval ℝ) (h : (0 : ℝ) ∈ (I 1 : Set ℝ)) :
    (Expr.div (.var 0) (.var 1)).intervalEval I = none := by
  simp [Expr.intervalEval, h]

-- Division by an interval excluding `0` is the quotient interval.
example (I : Fin 2 → NonemptyInterval ℝ) (h : (0 : ℝ) ∉ (I 1 : Set ℝ)) :
    (Expr.div (.var 0) (.var 1)).intervalEval I =
      some ((NonemptyInterval.realArithmetic (I 0) (I 1)).quotient h) := by
  simp [Expr.intervalEval, h]

-- An undefined divisor makes every enclosing expression undefined.
example (I : Fin 2 → NonemptyInterval ℝ) (h : (0 : ℝ) ∈ (I 1 : Set ℝ)) :
    (Expr.add (.var 0) (.div (.var 0) (.var 1))).intervalEval I = none := by
  simp [Expr.intervalEval, h]
