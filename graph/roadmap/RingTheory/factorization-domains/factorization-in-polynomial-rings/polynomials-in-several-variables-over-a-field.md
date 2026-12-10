# Polynomial rings in any set of variables over a unique factorization domain are unique factorization domains

Let $A$ be a commutative ring which is either the zero ring or a unique factorization domain. Let $S$ be any set, including an infinite set or the empty set. If $A$ is a unique factorization domain, then so is the polynomial ring $A[X_s:s\in S]$. If $A$ is the zero ring, the polynomial ring is also zero.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §4, Theorem 4.10, pp. 17–18: $k[X_1,\ldots,X_n]$ for a field $k$ and $n\geq0$.
- The Stacks Project Authors, [Tag 0BC1](https://stacks.math.columbia.edu/tag/0BC1), Lemma 10.120.10, second sentence ([pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L29578-L29580)): the same finite-variable field case. Neither cited statement gives the arbitrary-variable result or the multivariable result over a coefficient UFD that is not a field.
- Pinned formal statement: [MvPolynomial.uniqueFactorizationMonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniqueFactorization.lean#L128 "MvPolynomial.uniqueFactorizationMonoid").
