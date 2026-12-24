# Factorization of the numerator away from full powers of a linear polynomial

Let $V$ be a discrete valuation ring with maximal ideal $\pi V$, fraction field $K$ and residue field $V/\pi V=\mathbb F_q$. Fix $n\ge 2$. Take $\alpha$ in an algebraic closure of $K$, integral over $V$, with $[K(\alpha):K]\le n$. Let $m\in V[X]$ be its monic minimal polynomial over $K$, and let $O_\alpha$ be the integral closure of $V$ in $K(\alpha)$. Use the lifted products $\theta,h,H,F$ with $\widetilde 0=0$.

Suppose $m(X)\not\equiv (X-b)^n\pmod{\pi}$ for every $b\in\mathbb F_q$. There are polynomials $f_a\in V[X]$ indexed by $a\in\mathbb F_q$ such that

$$
H\theta^q=\prod_{a\in\mathbb F_q}f_a,\qquad
\overline m\mid\overline{f_a}\text{ in }\mathbb F_q[X]\text{ for every }a,
$$

where bars denote coefficientwise reduction. In particular $F(\alpha)\in O_\alpha$.

## Depends on

- [The lifted products in the Peruginelli and Werner construction](lifted-products-over-the-residue-field.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [The elements integral over a commutative ring form a subalgebra](../../../integral-extensions/algebraic-integers-ring.md)
- [Minimal polynomial of an algebraic element](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/minimal-polynomial.md)
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)

## Proof depends on

- [The degree of a simple algebraic extension is the degree of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-simple-algebraic-extension.md), to bound the degree of the polynomial before reduction.
- [Equivalent conditions for a Noetherian local domain to be a DVR](../../discrete-valuation-rings/dimension-one-characterizations.md), for integral closedness of the discrete valuation ring.
- [Integrality via the coefficients of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/is-integral-iff-coeff-mem-range.md), to reduce the minimal polynomial coefficientwise.
- [Irreducible elements in a monoid](../../../../Algebra/divisibility-and-gcd/irreducible-elements.md), for the factors of the reduction.
- Factorization of a monic polynomial over $\mathbb F_q$ into powers of distinct monic irreducibles, with the degree equal to the sum of the degrees counted with multiplicity.
- [Surjective coefficient maps lift every polynomial](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lifting-polynomials-through-coefficient-maps/surjective-coefficients.md), to lift the quotient of each reduced factor by the reduced minimal polynomial.

## Expansion

Group the shifted factors by the residue indexing the inner product in $h$, separating the powers with exponent $n-1$. Bound linear multiplicities by $n-1$ and those of degree $d>1$ by $\lfloor n/d\rfloor$. Pass from each reduced divisibility to $f_a(\alpha)\in\pi O_\alpha$ and combine the $q$ factors.

## Sources

- Giulio Peruginelli and Nicholas J. Werner, [*Properly integral polynomials over the ring of integer-valued polynomials on a matrix ring*](https://arxiv.org/pdf/1506.09083v2), arXiv:1506.09083v2 (24 April 2016), local setup and lifts, p. 3; Construction 2.1, p. 4; Lemma 2.10 and proof, pp. 7–8.
- The [arXiv record](https://arxiv.org/abs/1506.09083) gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*Journal of Algebra* **460** (2016), 320–339](https://doi.org/10.1016/j.jalgebra.2016.04.016) (not read; unverified).
