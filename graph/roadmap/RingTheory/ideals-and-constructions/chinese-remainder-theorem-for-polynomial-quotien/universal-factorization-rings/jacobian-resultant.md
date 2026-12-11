# The Jacobian of the coefficient equations is a signed resultant

Let $R$ be a commutative ring with identity, let $m,k\ge0$, and put $n=m+k$. Let $p\in R[X]$ have coefficient $1$ at $X^n$ and no terms above $n$. Let $g,h$ be the two universal factors in $U[X]$. Use the presentation with the lower coefficients of $g$ first and those of $h$ second, each in increasing exponent order. Its equations are the coefficients of $p-gh$ below degree $n$, ordered from $0$ to $n-1$. For this choice of signs and orders the Jacobian determinant in $U$ is

$$\Delta=(-1)^n\operatorname{Res}_X(g,h).$$

The resultant on the right uses $g$ as its first argument.

## Related results

- [The two universal factors multiply to the base-changed polynomial](product-of-universal-factors.md)
- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00UA](https://stacks.math.columbia.edu/tag/00UA), the displayed Jacobian and Sylvester matrices, for the relation to the resultant in the source’s presentation. The sign shown here is for the pinned presentation.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.UniversalFactorizationRing.jacobian_presentation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L507 "Polynomial.UniversalFactorizationRing.jacobian_presentation").
