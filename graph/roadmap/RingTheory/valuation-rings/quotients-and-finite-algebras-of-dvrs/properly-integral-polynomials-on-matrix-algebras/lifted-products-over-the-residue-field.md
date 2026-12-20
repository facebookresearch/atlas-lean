# The lifted products in the Peruginelli and Werner construction

Let $V$ be a discrete valuation ring with maximal ideal $\pi V$, fraction field $K$ and residue field $V/\pi V=\mathbb F_q$. Fix $n\ge 2$.

For each $b\in\mathbb F_q$ choose a representative $\widetilde b\in V$, with $\widetilde 0=0$. Let $\mathcal P$ consist of all monic irreducibles in $\mathbb F_q[X]$ whose degrees are between $2$ and $n$, inclusive. For $f\in\mathcal P$ choose a monic lift $\widetilde f\in V[X]$ of the same degree. Form the following polynomials, taking the products in $V[X]$:

$$
\theta(X)=\prod_{f\in\mathcal P}\widetilde f(X)^{\lfloor n/\deg f\rfloor},
\qquad h(X)=X^{n-1}\prod_{a\in\mathbb F_q^\times}(X^n+\pi\widetilde a),
$$

$$
H(X)=\prod_{b\in\mathbb F_q}h(X-\widetilde b),
\qquad F(X)=\frac{H(X)\theta(X)^q}{\pi^q}\in K[X].
$$

## Depends on

- [Discrete valuation rings](../../discrete-valuation-rings/discrete-valuation-ring.md)
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../../Algebra/divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Surjective coefficient maps lift every polynomial](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lifting-polynomials-through-coefficient-maps/surjective-coefficients.md), for lifting along the residue map.
- [A monic lift with the same natural degree](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lifting-polynomials-through-coefficient-maps/monic-lift.md), to choose lifts with the specified degrees.

## Sources

- Giulio Peruginelli and Nicholas J. Werner, [*Properly integral polynomials over the ring of integer-valued polynomials on a matrix ring*](https://arxiv.org/pdf/1506.09083v2), arXiv:1506.09083v2 (24 April 2016), the choice of representatives, p. 3, and Construction 2.1, p. 4.
- The [arXiv record](https://arxiv.org/abs/1506.09083) gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*Journal of Algebra* **460** (2016), 320–339](https://doi.org/10.1016/j.jalgebra.2016.04.016) (not read; unverified).
