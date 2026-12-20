/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Term count of a rational presentation

The count is attached to a numerator and denominator, not to their quotient in the function field.
-/

namespace Polynomial

/-- For polynomials $P,Q$ over an algebraically closed field $k$ of characteristic zero,
with $Q \ne 0$, the term count of $P/Q$ is the sum of the numbers of nonzero coefficients
of $P$ and $Q$ before cancellation. Each polynomial contributes separately at every exponent,
including zero. A zero numerator contributes nothing. The nonzero denominator is required
for the presentation, not for counting coefficients.

Source: [C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*
(§1, opening paragraph, p. 175; notation, p. 176; Main Theorem and comment on common factors,
p. 177; §3, pp. 184–185) (not read; unverified)][fuchs2012composite]. -/
@[expose] public noncomputable def rationalPresentationTermCount {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] (P Q : k[X]) (_hQ : Q ≠ 0) : ℕ :=
  P.support.card + Q.support.card

end Polynomial
