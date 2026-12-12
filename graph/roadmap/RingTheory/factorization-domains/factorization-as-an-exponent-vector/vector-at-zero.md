# The exponent vector assigned to zero

Let $M$ be a commutative unique factorization monoid with zero, equipped with a normalization of associates and decidable equality. For $a\in M$, let $F(a)$ be the finitely supported function $M\to\mathbb N$ that counts the occurrences of each element among the normalized irreducible factors of $a$.

At the absorbing element of $M$, one has $F(0_M)=0$, where the right side is the zero function. Thus even the coordinate at a normalized irreducible is zero, not infinity. This is a convention about the vector assigned to $0_M$, not an expression of $0_M$ as a product of irreducibles.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [factorization_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Finsupp.lean#L39 "factorization_zero").
