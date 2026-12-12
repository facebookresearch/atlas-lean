# Multiplication of nonzero elements adds their exponent vectors

Let $M$ be a commutative unique factorization monoid with zero, equipped with a normalization of associates and decidable equality. For $a\in M$, let $F(a)$ be the finitely supported function $M\to\mathbb N$ that counts the occurrences of each element among the normalized irreducible factors of $a$.

If $a,b\in M$ satisfy $a\ne0_M$ and $b\ne0_M$, then

$$F(ab)=F(a)+F(b).$$

Addition on the right is coordinate by coordinate: the count for a fixed normalized factor in $ab$ is the sum of its two counts. Neither input is required to be a nonunit.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [factorization_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Finsupp.lean#L52 "factorization_mul").
