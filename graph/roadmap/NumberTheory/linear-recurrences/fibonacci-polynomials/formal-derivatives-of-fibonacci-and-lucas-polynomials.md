# Formal derivatives of Fibonacci and Lucas polynomials

In $\mathbb Q[x]$ put $F_0=0$, $F_1=1$, $L_0=2$, $L_1=x$, and extend each family
by $P_{j+2}=xP_{j+1}+P_j$ for $j\ge0$.

With primes denoting formal differentiation with respect to $x$, for every integer
$n\ge0$ one has

$$
L_n'=nF_n,\qquad (x^2+4)F_n'=nL_n-xF_n.
$$

The second identity is a polynomial equality, including at the two complex zeros
of $x^2+4$.

## Depends on

- [Generalized Fibonacci polynomials](generalized-fibonacci-polynomials/generalized-fibonacci-polynomial.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- Linearity and the product rule for formal differentiation (Mathlib, `Polynomial.derivative_add`, `Polynomial.derivative_mul`).

## Expansion

Check the initial pairs, then differentiate the recurrence. Compare the resulting
polynomial equalities with the specialization of Theorem 6 to coefficients $x,1$.

## Sources

For comparison: Rigoberto Flórez, Robinson A. Higuita and Alexander Ramírez,
*The Resultant, the Discriminant, and the Derivative of Generalized Fibonacci Polynomials*,
Journal of Integer Sequences 22 (2019), Article 19.4.4, Theorem 6.

For the polynomial operations see Mathlib's [addition rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L125-L127)
and [product rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L227-L230).
