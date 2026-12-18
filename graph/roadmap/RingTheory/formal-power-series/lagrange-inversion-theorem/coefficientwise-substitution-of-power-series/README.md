# Coefficientwise substitution of power series

To compute one coefficient after substituting a family of series, expand each source monomial in the target variables. Two finiteness statements play different roles. The admissibility condition restricts which **variables** can contribute to each coefficient of the input family. Once it holds, only finitely many **source monomials** give a nonzero term in the calculation of any one output coefficient.

- [Admissible families of formal power series](admissible-families.md)
- [Only finitely many source monomials contribute to a given coefficient](finite-contributions.md)
- [The coefficient of a multivariate formal substitution](coefficient-formula.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [the admissibility conditions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Substitution.lean#L75-L79) and [the finite support and coefficient formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Substitution.lean#L330-L344).
