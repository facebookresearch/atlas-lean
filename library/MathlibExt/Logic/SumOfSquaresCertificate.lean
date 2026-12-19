/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic

/-!
# Sum-of-squares certificates of nonnegativity

A degree-`d` sum-of-squares certificate of `r ≥ 0` from equations `P i = 0` and inequalities
`Q j ≥ 0` writes `r` as a sum of squares, plus sums of squares times each `Q j`, plus
polynomial multiples of each `P i`, with every nonzero summand of total degree at most `d`.
The certificate predicate is defined by exactly this condition.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Logic.SumOfSquaresCertificateWanted

/-- Define degree-at-most-`d` sum-of-squares certificates of `r ≥ 0` from the finite
lists of equations `P i = 0` and inequalities `Q j ≥ 0` over the real polynomial ring.
The returned predicate is characterized by finite square witnesses, arbitrary polynomial
equation multipliers, the polynomial identity, and a total-degree bound on each individual
nonzero summand. Boolean equations contribute only when included in `P`. No coefficient
encoding or computational running time is specified.

Source: P. Raghavendra and B. Weitz, *On the bit complexity of sum-of-squares proofs*,
ICALP 2017, Definition 4, p. 80:4, https://doi.org/10.4230/LIPIcs.ICALP.2017.80. -/
@[nolint defsWithUnderscore]
public def sum_of_squares_certificate (n m t : ℕ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (Q : Fin t → MvPolynomial (Fin n) ℝ) :
    { Certificate : ℕ → MvPolynomial (Fin n) ℝ → Prop //
      ∀ (d : ℕ) (r : MvPolynomial (Fin n) ℝ), Certificate d r ↔
        ∃ (a : ℕ) (h : Fin a → MvPolynomial (Fin n) ℝ)
          (b : Fin t → ℕ) (s : (j : Fin t) → Fin (b j) → MvPolynomial (Fin n) ℝ)
          (multipliers : Fin m → MvPolynomial (Fin n) ℝ),
          r = (∑ k, h k ^ 2) + (∑ j, (∑ k, s j k ^ 2) * Q j) + ∑ i, multipliers i * P i ∧
          (∀ k, h k ^ 2 ≠ 0 → (h k ^ 2).totalDegree ≤ d) ∧
          (∀ j k, s j k ^ 2 * Q j ≠ 0 → (s j k ^ 2 * Q j).totalDegree ≤ d) ∧
          (∀ i, multipliers i * P i ≠ 0 → (multipliers i * P i).totalDegree ≤ d) } :=
  ⟨fun d r =>
      ∃ (a : ℕ) (h : Fin a → MvPolynomial (Fin n) ℝ)
        (b : Fin t → ℕ) (s : (j : Fin t) → Fin (b j) → MvPolynomial (Fin n) ℝ)
        (multipliers : Fin m → MvPolynomial (Fin n) ℝ),
        r = (∑ k, h k ^ 2) + (∑ j, (∑ k, s j k ^ 2) * Q j) + ∑ i, multipliers i * P i ∧
        (∀ k, h k ^ 2 ≠ 0 → (h k ^ 2).totalDegree ≤ d) ∧
        (∀ j k, s j k ^ 2 * Q j ≠ 0 → (s j k ^ 2 * Q j).totalDegree ≤ d) ∧
        (∀ i, multipliers i * P i ≠ 0 → (multipliers i * P i).totalDegree ≤ d),
    fun _ _ => Iff.rfl⟩

end MathlibExt.Logic.SumOfSquaresCertificateWanted
