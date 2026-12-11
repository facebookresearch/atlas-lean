# The universal coprime factorization ring is étale over the base

Let $R$ be a commutative ring with identity, let $m,k\ge0$, and put $n=m+k$. Let $p\in R[X]$ have coefficient $1$ at $X^n$ and no terms above $n$. Write $V$ for the ring obtained by inverting the factorization Jacobian in the universal ring for $p$ and the ordered slots $m,k$. Then $R\to V$ makes $V$ an étale $R$-algebra. This statement concerns the localized ring, without any Henselian or completeness hypothesis on $R$.

## Related results

- [Localizing the universal factorization ring for coprime factors](coprime-factorization-ring.md)
- [Hensel lifting of monic coprime factorizations](../../../valuation-rings/henselian-rings-and-hensel-s-lemma/exists-monic-coprime-factorization-of-is.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00UA](https://stacks.math.columbia.edu/tag/00UA), conclusion, for étaleness after the generic resultant is inverted; The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0ALH](https://stacks.math.columbia.edu/tag/0ALH), proof, for the construction after specialization.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.instEtaleUniversalCoprimeFactorizationRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L567 "Polynomial.instEtaleUniversalCoprimeFactorizationRing").
