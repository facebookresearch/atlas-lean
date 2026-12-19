# The translation-invariant quotient after subtracting the constant term

**Lemma (Reis, §2, proof of Theorem 1, at and immediately after equation (1), p. 3).** Let $q=p^k$, with $p$ prime and $k\ge 1$, and let $S$ be a nonzero $\mathbb F_p$-linear subspace of $\mathbb F_q$, where $\mathbb F_p$ is the prime subfield. Set

$$P_S(X)=\prod_{s\in S}(X-s).$$

Suppose $g\in\mathbb F_q[X]$ is nonconstant and $g(X+s)=g(X)$ in $\mathbb F_q[X]$ for every $s\in S$. Then there is a nonzero $G\in\mathbb F_q[X]$ such that

$$g(X)-g(0)=P_S(X)G(X),\qquad \deg G<\deg g.$$

The quotient satisfies $G(X+s)=G(X)$ for every $s\in S$.

Indeed, $g(s)=g(0)$ for each $s\in S$, so the distinct linear factors $X-s$ all divide $g(X)-g(0)$ and hence so does their product. The product has positive degree, so the quotient has smaller degree than $g$. Since both $g(X)-g(0)$ and $P_S(X)$ are unchanged by translation by $s\in S$, applying that translation to the factorization and cancelling $P_S(X)$ gives $G(X+s)=G(X)$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md)

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*](https://arxiv.org/pdf/1608.03915v2), arXiv:1608.03915v2 (4 September 2016), §2, proof of Theorem 1, at and immediately after equation (1), p. 3. Published as *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*, Journal of Pure and Applied Algebra 222 (2018), 1087–1094.
