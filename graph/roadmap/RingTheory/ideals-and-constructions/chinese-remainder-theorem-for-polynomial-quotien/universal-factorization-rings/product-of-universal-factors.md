# The two universal factors multiply to the base-changed polynomial

Let $R$ be a commutative ring with identity, let $m,k\ge0$, and put $n=m+k$. Let $p\in R[X]$ have coefficient $1$ at $X^n$ and no terms above $n$. In the universal factorization ring $U$ take the monic polynomials $g$ and $h$ whose lower coefficients are the images of the first and second lists of universal parameters, respectively. In $U[X]$ they satisfy

$$gh=p_U,$$

where $p_U$ denotes $p$ with its coefficients mapped along $R\to U$. The equality takes place in $U[X]$, not necessarily in $R[X]$.

## Related results

- [The universal factorization ring for a fixed monic polynomial](factorization-ring.md)

## Sources

- Letterio Gatto and Taíse Santiago, [*Schubert Calculus on a Grassmann Algebra*](https://doi.org/10.4153/CMB-2009-023-x), *Canadian Mathematical Bulletin* 52 (2009), 200–212, §3.1 (p. 204) and Remark 3.6 (p. 206), for the ordinary universal monic factorization in their graded setting. The remark is not a source for the coprime localization or its étaleness.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0ALH](https://stacks.math.columbia.edu/tag/0ALH), proof, where the two factors in the base-changed coefficient ring are written explicitly.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.UniversalFactorizationRing.factor₁_mul_factor₂](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L436 "Polynomial.UniversalFactorizationRing.factor₁_mul_factor₂").
