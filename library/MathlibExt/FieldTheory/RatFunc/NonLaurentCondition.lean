/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The non-Laurent condition for rational functions
-/

namespace RatFunc

/-- Let $K$ be an algebraically closed field of characteristic zero. A rational function
$h \in K(x)$ satisfies **NL** if it is nonconstant and, for every $a,b,c,d \in K$ with
$ad-bc \ne 0$, the linear fractional transformation applied to the value of $h$ gives
$(ah+b)/(ch+d) \notin K[x,x^{-1}]$. Here Laurent polynomials are finite sums of integer
powers of $x$ with coefficients in $K$. The field hypotheses specify the setting of NL;
the formula itself makes sense over any field.

Source: [C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*
(notation, pp. 176–177; Definition NL, p. 179)][fuchs2012composite] (not read; unverified). -/
@[expose] public def SatisfiesNL {K : Type*} [Field K] [_alg : IsAlgClosed K] [_char : CharZero K]
    (h : RatFunc K) : Prop :=
  (¬ ∃ t : K, h = C t) ∧
    ∀ a b c d : K, a * d - b * c ≠ 0 →
      (C a * h + C b) / (C c * h + C d) ∉
        Set.range (LaurentPolynomial.eval₂ C (Units.mk0 X X_ne_zero))

end RatFunc
