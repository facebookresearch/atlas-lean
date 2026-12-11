# The universal factorization ring is finite as a module

Let $R$ be a commutative ring with identity, let $m,k\ge0$, and put $n=m+k$. Let $p\in R[X]$ have coefficient $1$ at $X^n$ and no terms above $n$. The universal ring $U$ parametrizing the ordered factors of $p$ in slots $m,k$ is a finitely generated $R$-module. In particular the finiteness assertion is about module generators for the whole ring, not just generators of $U$ as an algebra.

## Related results

- [The universal factorization ring for a fixed monic polynomial](factorization-ring.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00SQ](https://stacks.math.columbia.edu/tag/00SQ), last paragraph, for finiteness of the generic coefficient map; The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0ALH](https://stacks.math.columbia.edu/tag/0ALH) for the base-change construction. The formal instance states module finiteness after specialization.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.instFiniteUniversalFactorizationRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L484 "Polynomial.instFiniteUniversalFactorizationRing").
