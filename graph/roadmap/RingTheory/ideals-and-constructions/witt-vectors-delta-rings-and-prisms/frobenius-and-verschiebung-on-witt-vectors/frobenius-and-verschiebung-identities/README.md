# Frobenius after Verschiebung on Witt vectors

For a prime $p$ and a commutative ring $R$ with identity, let $F$ and $V$ denote Frobenius and Verschiebung on the $p$-typical Witt vectors $W_p(R)$. Verschiebung inserts zero as the first Witt coordinate and shifts each old coordinate one place to the right. Every $x\in W_p(R)$ satisfies $F(V(x))=p\,x$, where $p\,x$ is the sum of $p$ copies of $x$ using Witt addition. There is no characteristic assumption on $R$.

## Idea

The order of these two operations matters. Composing in this order always recovers multiplication by the prime. To obtain the same formula for the reverse composition, one needs an extra condition on the coefficient ring. The projection formula links the two operations to multiplication of Witt vectors.

## Statements

- [Frobenius after Verschiebung multiplies by the prime](frobenius-after-verschiebung.md)
- [The projection formula for Verschiebung](projection-formula.md) — explains how multiplication passes across Verschiebung when Frobenius is applied to the other factor.
- [Verschiebung after Frobenius in characteristic p](verschiebung-after-frobenius.md) — reverses the order of the operators when the base has characteristic $p$.

## Sources

- J. Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1, Theorem 5.5 p. 16, Proposition 5.10(1)–(2) p. 18, and Remark 5.11 p. 19, specialized to the $p$-typical index set.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/WittVector/Identities.lean`, lines 43, 102 and 141.
