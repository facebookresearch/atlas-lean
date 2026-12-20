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

- [No subring lies strictly between a DVR and its fraction field](../exists-algebra-map-eq-of-mem-subring-of.md) uses the ambient inclusion $V\subset K$; the [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) is the quotient in which the representatives and the reductions of the lifted polynomials are specified.
- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md) describes the finite field of prime-power cardinality $q$; [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [Irreducible elements in a monoid](../../../../Algebra/divisibility-and-gcd/irreducible-elements.md) specify the polynomials indexing $\theta$, with leading coefficient one.
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md) uses polynomial evaluation in an endomorphism algebra, the operation used here on matrices with coefficients acting as scalars.
- [The elements integral over a commutative ring form a subalgebra](../../../integral-extensions/algebraic-integers-ring.md) gives the monic-equation meaning of integrality in the field $K(X)$ containing $A$.

## Proof depends on

The integral-closure criterion recalled on p. 3 tests integrality of $F$ over $A$ by its values on the elements $\alpha$ of an algebraic closure of $K$ that are integral over $V$ and have $[K(\alpha):K]\le n$: each $F(\alpha)$ must be integral over $V$. See [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md) for the ambient field and [Integrality via the coefficients of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/is-integral-iff-coeff-mem-range.md) for using a minimal polynomial over $K$ with coefficients in $V$.

- Lemma 2.4 evaluates the numerator at the companion matrix of $X^n$ and finds that it is not divisible entrywise by $\pi^q$, which proves $F\notin A$.
- If the minimal polynomial of $\alpha$ reduces to $(X-a)^n$, Proposition 2.9 applied after translation gives integrality of $h(\alpha-\widetilde a)/\pi^q$, while the remaining factors are integral over $V$.
- For every other reduction, Lemma 2.10 groups the numerator into $q$ factors whose values at $\alpha$ each belong to $\pi$ times the integral closure of $V$ in $K(\alpha)$, so $F(\alpha)$ belongs to that closure.

## Expansion

Formalize Construction 2.1 and the two conclusions of Theorem 2.2 for scalar polynomials on the full matrix ring over $V$.

## Sources

- Giulio Peruginelli and Nicholas J. Werner, [*Properly integral polynomials over the ring of integer-valued polynomials on a matrix ring*](https://doi.org/10.1016/j.jalgebra.2016.04.016), *Journal of Algebra* **460** (2016), 320–339, Zbl 1341.13007. Locators for [arXiv:1506.09083v2](https://arxiv.org/abs/1506.09083v2): polynomial evaluation and Definition 1.1, p. 2; local setup, integral-closure criterion and lifts, p. 3; Construction 2.1 and Theorem 2.2, p. 4; Lemma 2.4, pp. 4–5; Proposition 2.9 and Lemma 2.10, pp. 7–8; conclusion of the proof, p. 8.
- Related: [Divided differences that test all matrices of a given size](https://github.com/facebookresearch/atlas-lean/blob/382197f9c194649693fa65d4f513e4cbf677d980/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/integer-valued-polynomials-on-matrix-rings/all-matrices.md) characterizes membership in the ring tested here.
