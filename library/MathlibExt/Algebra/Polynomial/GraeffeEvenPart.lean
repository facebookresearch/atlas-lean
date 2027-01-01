/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Expand

/-!
# The even coefficient polynomial for Graeffe iteration

For a polynomial $P(X) = \sum_{i=0}^{n} b_i X^i$, the even coefficient polynomial is
$E_P(Y) = \sum_{j=0}^{\lfloor n/2 \rfloor} b_{2j} Y^j$: the coefficient of $X^{2j}$ in $P$ becomes
the coefficient of $Y^j$ in $E_P$.

## Main definitions

- `Polynomial.graeffeEvenPart`: the even coefficient polynomial $E_P$ of $P$.

## Main results

- `Polynomial.graeffeEvenPart_def`: the definition unfolded, as Mathlib's `Polynomial.contract 2`.
- `Polynomial.coeff_graeffeEvenPart`: the coefficient of $Y^j$ in $E_P$ is the coefficient of
  $X^{2j}$ in $P$.
- `Polynomial.graeffeEvenPart_eq_sum`: $E_P(Y) = \sum_{j=0}^{\lfloor n/2 \rfloor} b_{2j} Y^j$ for
  $P$ of degree $n$.
- `Polynomial.graeffeEvenPart_eq_zero_iff`: $E_P = 0$ exactly when all the coefficients of $P$ at
  even positions vanish.

## Implementation notes

- The definition is Mathlib's `Polynomial.contract 2`, which keeps the coefficients of $P$ at the
  multiples of $2$.
- The source works with complex polynomials of degree $n \ge 2$; the definition and the results
  hold over any commutative semiring, as Mathlib's `Polynomial.contract` requires, and for every
  polynomial.
- The degree $n$ is `P.natDegree`, which is $0$ for the zero polynomial.

## References

* [R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for
  complex root isolation based on the Pellet test and Newton iteration*][becker2016pellet], §3.2,
  Definition 2, p. 14.
-/

public section

set_option autoImplicit false

namespace Polynomial

variable {R : Type*} [CommSemiring R]

/-- **Even coefficient polynomial.** For a polynomial $P(X) = \sum_{i=0}^{n} b_i X^i$ over a
commutative semiring $R$, the even coefficient polynomial of $P$ is
$E_P(Y) = \sum_{j=0}^{\lfloor n/2 \rfloor} b_{2j} Y^j$. It is Mathlib's `Polynomial.contract 2 P`.

Source: [Becker, Sagraloff, Sharma and Yap, §3.2, Definition 2, p. 14][becker2016pellet], the
polynomial $F_e$ of a complex polynomial $F$ in Graeffe iteration. -/
noncomputable def graeffeEvenPart (P : R[X]) : R[X] :=
  contract 2 P

/-- The even coefficient polynomial of $P$ is Mathlib's `Polynomial.contract 2 P`, which keeps
the coefficients of $P$ at the multiples of $2$.

Source: [Becker, Sagraloff, Sharma and Yap, §3.2, Definition 2, p. 14][becker2016pellet]. -/
theorem graeffeEvenPart_def (P : R[X]) : graeffeEvenPart P = contract 2 P := by
  unfold graeffeEvenPart
  rfl

/-- The coefficient of $Y^j$ in the even coefficient polynomial $E_P$ is the coefficient of
$X^{2j}$ in $P$. This is Mathlib's `Polynomial.coeff_contract` for the factor $2$.

Source: [Becker, Sagraloff, Sharma and Yap, §3.2, Definition 2, p. 14][becker2016pellet]. -/
@[simp]
theorem coeff_graeffeEvenPart (P : R[X]) (j : ℕ) :
    (graeffeEvenPart P).coeff j = P.coeff (2 * j) := by
  rw [graeffeEvenPart_def, coeff_contract two_ne_zero, mul_comm]

/-- For a polynomial $P(X) = \sum_{i=0}^{n} b_i X^i$ of degree $n$, the even coefficient
polynomial is $E_P(Y) = \sum_{j=0}^{\lfloor n/2 \rfloor} b_{2j} Y^j$.

Source: [Becker, Sagraloff, Sharma and Yap, §3.2, Definition 2, p. 14][becker2016pellet]. -/
theorem graeffeEvenPart_eq_sum (P : R[X]) :
    graeffeEvenPart P =
      ∑ j ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * j)) * X ^ j := by
  ext j
  rw [coeff_graeffeEvenPart, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The even coefficient polynomial $E_P$ vanishes exactly when all the coefficients of $P$ at
even positions vanish; in particular $E_P = 0$ when they all vanish.

Source: the ATLAS page *The even coefficient polynomial for Graeffe iteration*, which states the
case where all the coefficients at even positions vanish; derived here from
`Polynomial.coeff_graeffeEvenPart`. -/
theorem graeffeEvenPart_eq_zero_iff (P : R[X]) :
    graeffeEvenPart P = 0 ↔ ∀ j, P.coeff (2 * j) = 0 := by
  constructor
  · intro h j
    rw [← coeff_graeffeEvenPart, h, coeff_zero]
  · intro h
    ext j
    rw [coeff_graeffeEvenPart, h, coeff_zero]

end Polynomial
