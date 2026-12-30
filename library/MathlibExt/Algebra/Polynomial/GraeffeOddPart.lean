/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# The odd coefficient polynomial for Graeffe iteration

For a polynomial `P = ∑ bᵢ Xⁱ` over a commutative semiring, the odd coefficient polynomial
`∑ b_{2j+1} Yʲ` collects the coefficients of the odd powers of `X`. It is defined with Mathlib's
`Polynomial.contract` and `Polynomial.divX`.

## Main definitions

* `Polynomial.graeffeOddPart P`: the odd coefficient polynomial of `P`.

## Main results

* `Polynomial.coeff_graeffeOddPart`: its coefficient of `Xʲ` is the coefficient of `X^{2j+1}` in
  `P`.
* `Polynomial.graeffeOddPart_eq_zero_iff`: it vanishes exactly when every odd-position coefficient
  of `P` vanishes.
* `Polynomial.graeffeOddPart_eq_sum`: it is the sum `∑_{j=0}^{⌊(n-1)/2⌋} b_{2j+1} Xʲ`.

## References

* [R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex
  root isolation based on the Pellet test and Newton iteration* (arXiv:1509.06231v4: §3.2,
  Definition 2, p. 14)][becker2016pellet].
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommSemiring R]

/-- **The odd coefficient polynomial for Graeffe iteration.** Let `R` be a commutative semiring and
`P(X) = ∑_{i=0}^{n} b_i X^i ∈ R[X]` of degree `n ≥ 1`. The odd coefficient polynomial of `P` is

`O_P(Y) = ∑_{j=0}^{⌊(n-1)/2⌋} b_{2j+1} Y^j ∈ R[Y]`

(`graeffeOddPart_eq_sum`). The coefficient of `X^{2j+1}` in `P` becomes the coefficient of `Y^j` in
`O_P` (`coeff_graeffeOddPart`); in particular, the coefficient of `X` in `P` becomes the constant
term of `O_P`. If all the odd-position coefficients vanish, then `O_P = 0`
(`graeffeOddPart_eq_zero_iff`).

The source takes `R = ℂ`, and the ATLAS roadmap page *The odd coefficient polynomial for Graeffe
iteration* takes `n ≥ 2`. In Lean `O_P` is again a polynomial in `X`, standing for `Y`, defined for
every polynomial `P` as `contract 2 P.divX`: `Polynomial.divX` drops the constant term and lowers
every exponent by one, and `Polynomial.contract 2` keeps the coefficients at even exponents and
halves those exponents.

Source: [R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for
complex root isolation based on the Pellet test and Newton iteration* (arXiv:1509.06231v4: §3.2,
Definition 2, p. 14, the formula for `F_o`)][becker2016pellet]. -/
noncomputable def graeffeOddPart (P : R[X]) : R[X] :=
  contract 2 P.divX

/-- **Unfolding the odd coefficient polynomial.** The odd coefficient polynomial of `P` is
`contract 2 P.divX`.

Source: [R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for
complex root isolation based on the Pellet test and Newton iteration* (arXiv:1509.06231v4: §3.2,
Definition 2, p. 14, the formula for `F_o`)][becker2016pellet]; its expression by `contract` and
`divX` is derived here. -/
theorem graeffeOddPart_def (P : R[X]) : graeffeOddPart P = contract 2 P.divX := by
  rw [graeffeOddPart]

/-- **Coefficients of the odd coefficient polynomial.** For every polynomial `P` and natural number
`j`, the coefficient of `X^j` in the odd coefficient polynomial of `P` is the coefficient of
`X^{2j+1}` in `P`; for `j = 0`, its constant term is the coefficient of `X` in `P`.

Source: [R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for
complex root isolation based on the Pellet test and Newton iteration* (arXiv:1509.06231v4: §3.2,
Definition 2, p. 14, the formula for `F_o`)][becker2016pellet]. -/
@[simp]
theorem coeff_graeffeOddPart (P : R[X]) (j : ℕ) :
    (graeffeOddPart P).coeff j = P.coeff (2 * j + 1) := by
  rw [graeffeOddPart, coeff_contract two_ne_zero, coeff_divX, mul_comm]

/-- **Vanishing of the odd coefficient polynomial.** The odd coefficient polynomial of a polynomial
`P` is zero exactly when every coefficient of `P` at an odd exponent `2j + 1` is zero.

Source: [R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for
complex root isolation based on the Pellet test and Newton iteration* (arXiv:1509.06231v4: §3.2,
Definition 2, p. 14, the formula for `F_o`)][becker2016pellet]; the ATLAS roadmap page *The odd
coefficient polynomial for Graeffe iteration*, which states that `O_P = 0` when all the
odd-position coefficients vanish; the converse is derived here. -/
theorem graeffeOddPart_eq_zero_iff (P : R[X]) :
    graeffeOddPart P = 0 ↔ ∀ j, P.coeff (2 * j + 1) = 0 := by
  constructor
  · intro h j
    rw [← coeff_graeffeOddPart, h, coeff_zero]
  · intro h
    ext j
    rw [coeff_graeffeOddPart, h, coeff_zero]

/-- **The odd coefficient polynomial as a sum.** For a polynomial `P` of natural degree `n`, the
odd coefficient polynomial of `P` is `∑_{j=0}^{m} b_{2j+1} X^j`, where `b_i` is the coefficient of
`X^i` in `P` and `m = (n - 1) / 2` in natural-number arithmetic, which is `⌊(n-1)/2⌋` for `n ≥ 1`.

Source: [R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for
complex root isolation based on the Pellet test and Newton iteration* (arXiv:1509.06231v4: §3.2,
Definition 2, p. 14, the formula for `F_o`)][becker2016pellet]. -/
theorem graeffeOddPart_eq_sum (P : R[X]) :
    graeffeOddPart P =
      ∑ j ∈ range ((P.natDegree - 1) / 2 + 1), C (P.coeff (2 * j + 1)) * X ^ j := by
  ext i
  rw [coeff_graeffeOddPart, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with hi
  · rfl
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end Polynomial
