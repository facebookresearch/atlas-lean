# A properly integral polynomial for a matrix ring over a DVR

Let $V$ be a discrete valuation ring, let $\pi$ generate its maximal ideal, and let $K$ be its fraction field. Identify $V/\pi V$ with the finite field $\mathbb F_q$. For an integer $n\ge 2$, consider the ring

$$
A=\operatorname{Int}_K(M_n(V))=\{g\in K[X]:g(C)\in M_n(V)\text{ for every }C\in M_n(V)\}.
$$

Evaluation takes place in $M_n(K)$ using matrix powers: if $g(X)=\sum_j c_j X^j$, then $g(C)=\sum_j c_j C^j$ with $C^0=I_n$. It is not evaluation on individual entries.

For each $b\in\mathbb F_q$ choose a representative $\widetilde b\in V$, with $\widetilde 0=0$. Let $\mathcal P$ consist of all monic irreducibles in $\mathbb F_q[X]$ whose degrees are between $2$ and $n$, inclusive. For $f\in\mathcal P$ choose a monic lift $\widetilde f\in V[X]$ of the same degree. Form the following polynomials, taking the products in $V[X]$:

$$
\theta(X)=\prod_{f\in\mathcal P}\widetilde f(X)^{\lfloor n/\deg f\rfloor},
\qquad h(X)=X^{n-1}\prod_{a\in\mathbb F_q^\times}(X^n+\pi\widetilde a),
$$

$$
H(X)=\prod_{b\in\mathbb F_q}h(X-\widetilde b),
\qquad F(X)=\frac{H(X)\theta(X)^q}{\pi^q}\in K[X].
$$

**Theorem.** The polynomial $F$ is integral over $A$ but $F\notin A$. Thus $F$, as an element of $K(X)$, satisfies a monic equation with coefficients in $A$, although some matrix in $M_n(V)$ has image under $F$ outside $M_n(V)$.

## Depends on

- [The lifted products in the Peruginelli and Werner construction](lifted-products-over-the-residue-field.md)
- [Scalar polynomials taking integral matrix values](../../../../Algebra/polynomials/denominators-of-rational-polynomials/integer-valued-polynomials-on-matrix-rings/matrix-values.md)
- [The elements integral over a commutative ring form a subalgebra](../../../integral-extensions/algebraic-integers-ring.md)

## Proof depends on

- [Failure of the matrix test at the nilpotent companion matrix](failure-at-the-nilpotent-companion.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [The degree of a simple algebraic extension is the degree of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-simple-algebraic-extension.md)
- [Equivalent conditions for a Noetherian local domain to be a DVR](../../discrete-valuation-rings/dimension-one-characterizations.md)
- [Integrality via the coefficients of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/is-integral-iff-coeff-mem-range.md)
- The integral-closure criterion recalled on p. 3: test a polynomial in $K[X]$ on all elements $\alpha$ integral over $V$ of degree at most $n$ over $K$, requiring each value to be integral over $V$.
- [The value of the local factor when the minimal polynomial reduces to a power of the variable](value-at-a-root-with-pure-power-reduction.md), after translating the argument by a residue representative.
- [Factorization of the numerator away from full powers of a linear polynomial](factorization-away-from-linear-powers.md)

## Expansion

Supply the integral-closure criterion for the full matrix ring. If the minimal polynomial reduces to $(X-b)^n$, identify the minimal polynomial of $\alpha-\widetilde b$ by translation, apply the local estimate and check integrality of the remaining factors. Use the numerator factorization for every other reduction, including degree below $n$. Separate these scalar tests from the matrix witnessing nonmembership.

## Related topics

- [Divided differences that test all matrices of a given size](../../../../Algebra/polynomials/denominators-of-rational-polynomials/integer-valued-polynomials-on-matrix-rings/all-matrices.md) characterizes membership in the ring tested here.

## Sources

- Giulio Peruginelli and Nicholas J. Werner, [*Properly integral polynomials over the ring of integer-valued polynomials on a matrix ring*](https://arxiv.org/pdf/1506.09083v2), arXiv:1506.09083v2 (24 April 2016), evaluation and Definition 1.1, p. 2; the integral-closure criterion (attributed there to [22, Corollary 16]) and lifts, p. 3; Construction 2.1 and Theorem 2.2, p. 4; Lemma 2.4, pp. 4–5; Proposition 2.9 and Lemma 2.10, pp. 7–8; conclusion of the proof of Theorem 2.2, p. 8.
- The [arXiv record](https://arxiv.org/abs/1506.09083) gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*Journal of Algebra* **460** (2016), 320–339](https://doi.org/10.1016/j.jalgebra.2016.04.016) (not read; unverified).
- Zbl 1341.13007 (not read; unverified).
