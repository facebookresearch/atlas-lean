# Coefficientwise substitution of power series

To compute one coefficient after substituting a family of series, expand each source monomial in the target variables. Two finiteness statements play different roles. The admissibility condition restricts which **variables** can contribute to each coefficient of the input family. Once it holds, only finitely many **source monomials** give a nonzero term in the calculation of any one output coefficient.

- [Admissible families of formal power series](admissible-families.md)
- [Only finitely many source monomials contribute to a given coefficient](finite-contributions.md)
- [The coefficient of a multivariate formal substitution](coefficient-formula.md)

## Related results

- [An admissible right inverse equals the constructed reverse](https://github.com/facebookresearch/atlas-lean/blob/8fb5f9be9613bcb8c61f067a47beef2a0080578d/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/reverting-a-formal-power-series/uniqueness-of-a-right-inverse.md), for uniqueness of an inverse under substitution.
- [The coupled series in multivariate inversion](https://github.com/facebookresearch/atlas-lean/blob/5317fef83fba5824a674fc0f57338add0eb2a007/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/multivariate-lagrange-inversion-by-rooted-trees/coupled-series.md), for simultaneous substitution into a finite implicit system.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [the admissibility conditions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Substitution.lean#L75-L79) and [the finite support and coefficient formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Substitution.lean#L330-L344).
