# The coefficient of a multivariate formal substitution

Let $I,J$ be sets, $R,S$ commutative rings with identity, and $\phi:R\to S$ the structure map of an $R$-algebra. Write $f_d=[X^d]f$ for the coefficients of a formal series $f$ over $R$ in variables $(X_i)_{i\in I}$. To substitute $X_i\mapsto a_i$, take series $a_i$ over $S$ in variables $(Y_j)_{j\in J}$. Assume their constant coefficients are nilpotent and, at each target monomial, only finitely many $a_i$ have a nonzero coefficient.

For every finitely supported $e:J\to\mathbb N$, the coefficient of $Y^e$ in the substituted series $f(a)$ is

$$[Y^e]f(a)=\sum_d\phi(f_d)\,[Y^e]\!\left(\prod_{i:\,d(i)\ne0}a_i^{d(i)}\right).$$

Here $d$ ranges over the finitely supported maps $I\to\mathbb N$. The product is $1$ for $d=0$, and the sum is taken over the nonzero summands, of which there are finitely many for this $e$. The coefficient map $\phi$ acts on $f_d$ before multiplication in $S$.

## Related results

- [Only finitely many source monomials contribute to a given coefficient](finite-contributions.md)
- [Admissible families of formal power series](admissible-families.md)
- [The coupled series in multivariate inversion](https://github.com/facebookresearch/atlas-lean/blob/5317fef83fba5824a674fc0f57338add0eb2a007/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/multivariate-lagrange-inversion-by-rooted-trees/coupled-series.md), for an application to a finite coupled system.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.coeff_subst](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Substitution.lean#L337 "MvPowerSeries.coeff_subst").
