# Localizing the universal factorization ring for coprime factors

Let $R$ be a commutative ring with identity, let $m,k\ge0$, and put $n=m+k$. Let $p\in R[X]$ have coefficient $1$ at $X^n$ and no terms above $n$. Form the universal factorization ring $U$ in slots $m,k$. Let $\Delta\in U$ be the Jacobian determinant of the coefficient equations for the two ordered factors. The **universal coprime factorization ring** for these data is $V=U[1/\Delta]$, the localization at the powers of $\Delta$.

## Related results

- [The universal factorization ring for a fixed monic polynomial](factorization-ring.md)
- [The Jacobian of the coefficient equations is a signed resultant](jacobian-resultant.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00UA](https://stacks.math.columbia.edu/tag/00UA), final display, for localization of the generic coefficient ring at its Jacobian determinant. The pinned definition uses the determinant after specialization to $p$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.UniversalCoprimeFactorizationRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L536 "Polynomial.UniversalCoprimeFactorizationRing").
