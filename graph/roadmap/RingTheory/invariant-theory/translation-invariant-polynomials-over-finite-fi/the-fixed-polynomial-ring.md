# The polynomial ring fixed by a translation subspace

Let $q=p^k$, with $p$ prime and $k\ge1$. For a nonzero $\mathbb F_p$-linear subspace $S\subseteq\mathbb F_q$ of dimension $r$, put

$$P_S(X)=\prod_{s\in S}(X-s).$$

A polynomial $g\in\mathbb F_q[X]$ satisfies $g(X+s)=g(X)$ for every $s\in S$ if and only if $g(X)=f(P_S(X))$ for some $f\in\mathbb F_q[X]$. Thus the fixed subring is $\mathbb F_q[P_S(X)]$. The degree of each nonconstant fixed polynomial is divisible by $|S|=p^r$.

The translation equalities are in the polynomial ring, not just equalities of functions on the elements of $\mathbb F_q$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md)

## Proof depends on

- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md), for the action on the factors in the product.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), to see that the remainder of $g-g(0)$ on division by $P_S$ vanishes when it vanishes on all of $S$.
- [The translation-invariant quotient after subtracting the constant term](translation-invariant-quotient.md), for the induction step that lowers the degree while preserving translation invariance.

## Expansion


Use the translation-invariant quotient after subtracting the constant term for the degree-reducing step in Reis, §2, Theorem 1 (p. 3). Complete the induction that expresses each fixed polynomial as a composition with $P_S$, the converse using the translation invariance of $P_S$, and the degree divisibility conclusion.

## Related results

- [The monic polynomial attached to a finite-field subspace](https://github.com/facebookresearch/atlas-lean/blob/79383ce606882d0fa339590c7b66a76c84b6e166/graph/roadmap/Algebra/zeros-of-polynomials/subspace-polynomials-over-finite-fields/root-product.md)
- [The roots of $X^p-X$ are the prime subfield](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/roots-of-x-p-minus-x.md)

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*](https://arxiv.org/pdf/1608.03915v2), arXiv:1608.03915v2 (4 September 2016), §2, Theorem 1 and its proof, p. 3. Published as *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*, Journal of Pure and Applied Algebra 222 (2018), 1087–1094.
