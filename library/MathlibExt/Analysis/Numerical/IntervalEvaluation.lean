/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Interval.Basic
public import MathlibExt.Analysis.Numerical.IntervalExpressions
public import MathlibExt.Analysis.Numerical.RealIntervalArithmetic

/-!
# Interval evaluation of an arithmetic expression

Evaluating an arithmetic expression on real intervals, with each operation replaced by the
corresponding interval arithmetic operation, gives its natural interval extension. The evaluation
is undefined when a divisor interval contains zero.
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical.Certified.RatInterval.Expr

open scoped Classical in
/-- **Interval evaluation of an arithmetic expression.** Let `e` be an arithmetic expression
(`MathlibExt.Analysis.Numerical.Certified.RatInterval.Expr`) in variables of type `α`, and assign to
each variable `a` a nonempty closed real interval `I a` (`NonemptyInterval ℝ`). The interval
evaluation of `e` is defined by recursion on `e`: a variable `a` evaluates to `I a`, and
`e₁ + e₂`, `e₁ - e₂`, `e₁ * e₂` and `e₁ / e₂` evaluate to the sum, difference, product and
quotient (`NonemptyInterval.realArithmetic`) of the evaluations of `e₁` and `e₂`. It is `none`,
that is, undefined, exactly when some divisor interval met in the recursion contains `0`. As a
function of the intervals it is the natural interval extension of `e`, and it depends on the
expression, not only on the function it computes.

The page's expressions are built from variables by the four binary operations. The expressions
`Expr` also allow a rational constant `q`, which evaluates to the one-point interval `[q, q]`
(`NonemptyInterval.pure`), and a negation `-e₁`, which evaluates to the interval of negatives
`-E₁` of the evaluation `E₁` of `e₁`.

Source: as defined on the repository page `graph/roadmap/Analysis/numerical-analysis/`
`interval-arithmetic-and-certified-computation/interval-arithmetic/`
`interval-evaluation-of-an-expression.md`, which credits [T. Hickey, Q. Ju and M. H. van Emden,
*Interval arithmetic: from principles to implementation* (Section 3, the evaluation $E|V$ of an
expression $E$ in an environment $V$ that assigns values to its variables and functions to its
function symbols, with intervals for the variables and the interval operations for the function
symbols)][hickey2001interval] (not read; unverified). -/
noncomputable def intervalEval {α : Type*} (I : α → NonemptyInterval ℝ) :
    Expr α → Option (NonemptyInterval ℝ)
  | .var a => some (I a)
  | .const q => some (NonemptyInterval.pure (q : ℝ))
  | .neg e => (e.intervalEval I).map (-·)
  | .add e₁ e₂ => (e₁.intervalEval I).bind fun X =>
      (e₂.intervalEval I).map fun Y => (NonemptyInterval.realArithmetic X Y).sum
  | .sub e₁ e₂ => (e₁.intervalEval I).bind fun X =>
      (e₂.intervalEval I).map fun Y => (NonemptyInterval.realArithmetic X Y).difference
  | .mul e₁ e₂ => (e₁.intervalEval I).bind fun X =>
      (e₂.intervalEval I).map fun Y => (NonemptyInterval.realArithmetic X Y).product
  | .div e₁ e₂ => (e₁.intervalEval I).bind fun X =>
      (e₂.intervalEval I).bind fun Y =>
        if h : (0 : ℝ) ∉ (Y : Set ℝ) then some ((NonemptyInterval.realArithmetic X Y).quotient h)
        else none

end MathlibExt.Analysis.Numerical.Certified.RatInterval.Expr
