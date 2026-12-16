# A natural power scales the exponent vector

Let $M$ be a commutative unique factorization monoid with zero, equipped with a normalization of associates and decidable equality. For $a\in M$, let $F(a)$ be the finitely supported function $M\to\mathbb N$ that counts the occurrences of each element among the normalized irreducible factors of $a$.

For every $a\in M$ and $n\in\mathbb N$,

$$F(a^n)=n\,F(a).$$

The right side means $n$-fold addition of the vector, including the zero vector for the empty sum when $n=0$. The assertion does not exclude $a=0_M$; as usual for natural powers, $a^0=1_M$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [factorization_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Finsupp.lean#L57 "factorization_pow").
