# The support consists of the distinct normalized factors

Let $M$ be a commutative unique factorization monoid with zero, equipped with a normalization of associates and decidable equality. For $a\in M$, let $F(a)$ be the finitely supported function $M\to\mathbb N$ that counts the occurrences of each element among the normalized irreducible factors of $a$.

For every $a\in M$, the support $\{p\in M:F(a)(p)\ne 0\}$ is the finite set obtained by forgetting repetitions in the multiset of normalized factors of $a$. Passing to the support keeps which factors occur, not how often each occurs.

## Sources

- A. Geroldinger and Q. Zhong, [*Factorization theory in commutative monoids*](https://doi.org/10.1007/s00233-019-10079-0), *Semigroup Forum* **100** (2020), 22–51, §2.1, the displayed representation of an element of the free abelian monoid and the following definition of support, for support defined by positive exponents in the free abelian monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [support_factorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Finsupp.lean#L46 "support_factorization").
