# Eisenstein's criterion over a unique factorization domain

Let $R$ be a unique factorization domain with field of fractions $F$, and let

$$
f = a_m X^m + a_{m-1} X^{m-1} + \dots + a_0, \qquad a_0, \dots, a_m \in R.
$$

Suppose that there is an irreducible element $p$ of $R$ such that $p$ does not divide $a_m$, $p$ divides each of $a_{m-1}, \dots, a_0$, and $p^2$ does not divide $a_0$. Then $f$ is irreducible in $F[X]$: it is nonconstant and is not a product of two polynomials of $F[X]$ of lower degree.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Gauss's lemma: a factorization over the field of fractions gives one over the ring](gauss-lemma-factorization.md)

## Remarks

- Mathlib proves a form with a prime ideal over an arbitrary integral domain, with the conclusion in the polynomial ring itself: if $P$ is a prime ideal of an integral domain $R$ and $f \in R[X]$ is primitive in Mathlib's sense, of positive degree, with leading coefficient not in $P$, every other coefficient in $P$ and constant coefficient not in $P^2$, then $f$ is irreducible in $R[X]$ ([Polynomial.irreducible_of_eisenstein_criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Eisenstein/Criterion.lean#L174 "Polynomial.irreducible_of_eisenstein_criterion"); in terms of [Polynomial.IsEisensteinAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Eisenstein/Basic.lean#L56 "Polynomial.IsEisensteinAt"), [Polynomial.IsEisensteinAt.irreducible](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Eisenstein/Basic.lean#L228 "Polynomial.IsEisensteinAt.irreducible")).

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 1, subsection "Factoring polynomials": Proposition 1.16 (Eisenstein's criterion), p. 12, states the criterion for $f \in \mathbb{Z}[X]$ and a prime number $p$, with conclusion that $f$ is irreducible in $\mathbb{Q}[X]$. The paragraph after its proof, p. 13, states that Propositions 1.13, 1.14 and 1.16 hold "mutatis mutandis with $\mathbb{Z}$ replaced by a unique factorization domain $R$ (replace $\mathbb{Q}$ with the field of fractions of $R$ and $p$ with an irreducible element of $R$)", which is the statement above. Irreducibility in $F[X]$ is meant as Milne defines it for polynomials over a field, p. 10.
