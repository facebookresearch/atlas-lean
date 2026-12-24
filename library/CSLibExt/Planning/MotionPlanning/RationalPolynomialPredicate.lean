/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic

/-!
# Rational polynomial predicates for motion planning

An atom compares a rational polynomial with zero. Conjunction, disjunction and negation
build predicates from atoms, and `RationalPolynomialPredicate.eval` gives their truth
at real points.
-/

@[expose] public section

namespace Cslib.Planning.MotionPlanning

namespace RationalPolynomialPredicate

inductive Comparison where
  | eq | ne | lt | gt | le | ge

end RationalPolynomialPredicate

inductive RationalPolynomialPredicate (n : ℕ) where
  | atom (p : MvPolynomial (Fin n) ℚ) (c : RationalPolynomialPredicate.Comparison)
  | and (φ ψ : RationalPolynomialPredicate n)
  | or (φ ψ : RationalPolynomialPredicate n)
  | not (φ : RationalPolynomialPredicate n)

namespace RationalPolynomialPredicate

variable {n : ℕ}

/-- A quantifier-free rational polynomial predicate in $n$ coordinates is built from atoms by
conjunction, disjunction and negation. At a point $x\in\mathbb R^n$, an atom evaluates a
polynomial $p\in\mathbb Q[X_1,\ldots,X_n]$ at $x$, using the rational coefficients as reals,
and compares its value with zero by one of $=,\ne,<,>,\le,\ge$. Conjunction, disjunction and
negation act on the resulting propositions.

Source: [S. M. LaValle, *Planning Algorithms* (§6.4.1, p. 282, before (6.8))][lavalle2006planning]
(not read; unverified). -/
def eval (x : Fin n → ℝ) : RationalPolynomialPredicate n → Prop
  | .atom p c =>
    let v := MvPolynomial.aeval x p
    match c with
    | .eq => v = 0
    | .ne => v ≠ 0
    | .lt => v < 0
    | .gt => 0 < v
    | .le => v ≤ 0
    | .ge => 0 ≤ v
  | .and φ ψ => eval x φ ∧ eval x ψ
  | .or φ ψ => eval x φ ∨ eval x ψ
  | .not φ => ¬ eval x φ

end RationalPolynomialPredicate

end Cslib.Planning.MotionPlanning
