# Products of restricted series over an ultrametric ring

Let $R$ be a normed ring whose distance satisfies the strong triangle inequality. Fix a set $S$ and any real weights $c:S\to\mathbb R$. If $f$ and $g$ are formal series over $R$ in these variables and both are restricted at $c$, their product $fg$ is restricted at $c$. The conclusion is decay of the weighted coefficients of the formal product, not multiplicativity of a norm.

For the coefficient condition, see [Restrictedness as decay outside finite sets of monomials](weighted-decay.md).

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727, fall 2004 (PDF dated 23 September 2004), p. 1, “Tate algebras,” for closure of the usual Tate algebra under the series product over a complete ultrametric field.
- Xavier Caruso, Tristan Vaccon and Thibaut Verron, [*Gröbner bases over Tate algebras*](https://arxiv.org/pdf/1901.09574v1), arXiv:1901.09574v1 (28 January 2019), §2.1, Definition 2.1, PDF p. 2, for the weighted Tate algebra in finite dimension. The pinned product result does not require a field, completeness or positive weights.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.IsRestricted.mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Restricted.lean#L130 "MvPowerSeries.IsRestricted.mul").
