# The homomorphism induced by an additive embedding of exponents

Let $G$ and $D$ be partially ordered additive commutative monoids in which translation preserves and reflects the order. Let $i:G\to D$ be an injective homomorphism of additive monoids such that $i(a)\le i(b)$ if and only if $a\le b$. Let $R$ have a commutative additive monoid, a unital multiplication distributing on both sides, and absorbing zero. Multiplication in $R$ need not be associative or commutative.

Moving the coefficient at $a$ to $i(a)$ and setting coefficients outside $i(G)$ to zero defines a homomorphism from the Hahn series on $G$ to those on $D$. It preserves $0$, $1$, addition and multiplication. In particular the coefficient of the unit remains at exponent zero because $i(0)=0$.

## Related results

- [Expansion of Laurent series](../expansion-and-decimation-of-laurent-series/expand.md)

## Sources

- Salma Kuhlmann and Michele Serra, [*The automorphism group of a valued field of generalised formal power series*](https://arxiv.org/pdf/2107.03362v1), arXiv:2107.03362v1, Definition 3.5.2, equation (3.20), p. 15, for an automorphism of a Hahn field induced by an automorphism of its ordered exponent group with the coefficient field fixed; the general construction here need not be an automorphism.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.embDomainRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Multiplication.lean#L881 "HahnSeries.embDomainRingHom").
