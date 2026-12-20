# The value of the local factor when the minimal polynomial reduces to a power of the variable

Let $V$ be a discrete valuation ring with maximal ideal $\pi V$, fraction field $K$ and residue field $V/\pi V=\mathbb F_q$. Fix $n\ge 2$. Take $\alpha$ in an algebraic closure of $K$, integral over $V$, with $[K(\alpha):K]\le n$. Let $m\in V[X]$ be its monic minimal polynomial over $K$, and let $O_\alpha$ be the integral closure of $V$ in $K(\alpha)$. Use the lifted products $\theta,h,H,F$ with $\widetilde 0=0$.

If $m(X)\equiv X^n\pmod{\pi}$, then $h(\alpha)/\pi^q\in O_\alpha$.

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
- [Elementary symmetric polynomials](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/elementary-polynomials.md)
- [The fundamental theorem of symmetric polynomials](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/fundamental-theorem.md)
- The weighted divisibility in Lemma 2.6 and the two estimates of Proposition 2.8 for $m=X^n+\pi\sum_{i=0}^{n-1}a_iX^i$, according as $a_0$ belongs to $\pi V$ or not.

## Expansion

Count roots with multiplicities. If $a_0\in\pi V$, bound the elementary symmetric polynomials of their $(n-1)$st powers to obtain a monic equation over $V$ for $\alpha^{n-1}/\pi$. Otherwise pair $\alpha^{n-1}$ with the factor indexed by the residue of $a_0$ and prove divisibility by $\pi^2$ in $O_\alpha$. Account for all remaining factors of $h$ in each case.

## Sources

- Giulio Peruginelli and Nicholas J. Werner, [*Properly integral polynomials over the ring of integer-valued polynomials on a matrix ring*](https://arxiv.org/pdf/1506.09083v2), arXiv:1506.09083v2 (24 April 2016), local setup and lifts, p. 3; Construction 2.1, p. 4; Lemma 2.6, pp. 5–6, Proposition 2.8, p. 6, and Proposition 2.9 and proof, p. 7.
- The [arXiv record](https://arxiv.org/abs/1506.09083) gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*Journal of Algebra* **460** (2016), 320–339](https://doi.org/10.1016/j.jalgebra.2016.04.016) (not read; unverified).
