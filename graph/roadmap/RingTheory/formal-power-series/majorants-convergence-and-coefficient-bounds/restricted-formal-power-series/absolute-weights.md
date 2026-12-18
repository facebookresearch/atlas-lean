# Replacing the weights by their absolute values preserves restrictedness

Let $f$ be a formal series in variables indexed by a set $S$ over a normed ring $R$. For arbitrary real weights $c:S\to\mathbb R$, set $d(s)=|c(s)|$ for each $s$. Then $f$ is restricted at $d$ if and only if it is restricted at $c$. The condition compared is convergence of the weighted coefficient family to zero, not equality of its signed terms.

For the coefficient condition, see [Restrictedness as decay outside finite sets of monomials](weighted-decay.md).

## Sources

- Xavier Caruso, Tristan Vaccon and Thibaut Verron, [*Gröbner bases over Tate algebras*](https://arxiv.org/pdf/1901.09574v1), arXiv:1901.09574v1 (28 January 2019), §2.1, Definition 2.1, PDF p. 2, for the valued-field restriction condition with positive multiplicative radii. The extension to signed weights and the equivalence are the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.isRestricted_abs_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Restricted.lean#L50 "MvPowerSeries.isRestricted_abs_iff").
