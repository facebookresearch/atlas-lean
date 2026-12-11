# Equal exponent vectors of nonzero elements determine associates

Let $M$ be a commutative unique factorization monoid with zero, equipped with a normalization of associates and decidable equality. For $a\in M$, let $F(a)$ be the finitely supported function $M\to\mathbb N$ that counts the occurrences of each element among the normalized irreducible factors of $a$.

Let $a,b\in M$ both be nonzero. If $F(a)=F(b)$ as functions on $M$, then $a$ and $b$ are associates: there exists a unit $u$ of $M$ with $b=au$. The conclusion is equality up to a unit, not necessarily equality of $a$ and $b$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (2.6), p. 8, for uniqueness of nonzero factorizations up to ordering and units in a unique factorization domain. The statement here uses only the multiplicative monoid hypotheses.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [associated_of_factorization_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Finsupp.lean#L61 "associated_of_factorization_eq").
