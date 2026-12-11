# The localized universal factors generate the unit ideal

Let $R$ be a commutative ring with identity, let $m,k\ge0$, and put $n=m+k$. Let $p\in R[X]$ have coefficient $1$ at $X^n$ and no terms above $n$. Let $V$ be the universal coprime factorization ring in slots $m,k$, and let $g_V,h_V\in V[X]$ be the coefficientwise images of the two universal factors. These polynomials are coprime in the Bézout sense: there exist $u,v\in V[X]$ such that

$$u g_V+v h_V=1.$$

The unit ideal is generated in the polynomial ring, not just after passing to a field.

## Related results

- [Localizing the universal factorization ring for coprime factors](coprime-factorization-ring.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00UA](https://stacks.math.columbia.edu/tag/00UA), equivalence of the resultant and coprimality conditions in the fibers; the pinned result gives coprimality in the localized polynomial ring itself.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.UniversalCoprimeFactorizationRing.isCoprime_factor₁_factor₂](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L554 "Polynomial.UniversalCoprimeFactorizationRing.isCoprime_factor₁_factor₂").
