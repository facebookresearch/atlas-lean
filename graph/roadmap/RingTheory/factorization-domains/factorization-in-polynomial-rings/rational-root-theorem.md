# Rational root theorem

Let $f = a_m X^m + a_{m-1} X^{m-1} + \dots + a_0$ be a polynomial with integer coefficients $a_0, \dots, a_m$, and let $r \in \mathbb{Q}$ be a root of $f$. Write $r = c/d$ with $c, d \in \mathbb{Z}$, $d \ne 0$ and $\gcd(c, d) = 1$. Then $c$ divides $a_0$ and $d$ divides $a_m$.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Divisibility of a product through the gcd](../../../NumberTheory/primes-primality/divisibility-factorization/divisor-sets-gcds-and-least-common-multiples/int-dvd-mul-iff-div-gcd-dvd.md)

## Remarks

- Mathlib proves a version over a unique factorization domain $A$ with field of fractions $K$: for a root $r \in K$ of $p \in A[X]$, the numerator of $r$ that Mathlib chooses divides the constant coefficient of $p$ ([num_dvd_of_is_root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L68 "num_dvd_of_is_root")) and its chosen denominator divides the leading coefficient of $p$ ([den_dvd_of_is_root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L88 "den_dvd_of_is_root")).

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 1, subsection "Factoring polynomials", Proposition 1.11, p. 11.
