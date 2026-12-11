# Formal series inherit the absence of zero divisors

Let $R$ be a unital semiring, not necessarily commutative, and $I$ any set. Write $A=R[[X_i:i\in I]]$ for formal series in commuting central indeterminates, with a coefficient for each finitely supported exponent vector $I\to\mathbb N$. Assume that $ab=0$ in $R$ implies $a=0$ or $b=0$. The corresponding implication holds for series: for $F,G\in A$,

$$FG=0\quad\Longrightarrow\quad F=0\ \text{or}\ G=0.$$

No separate $1_R\ne0_R$ assumption is needed. This is a statement about zero products, not an assertion of cancellation for equal nonzero products in arbitrary semirings.

## Related results

- [Power series over a domain form a domain](https://github.com/facebookresearch/atlas-lean/blob/1e226caaf4e57868f713c3b315f0be98abde7ceb/graph/roadmap/RingTheory/formal-power-series/units-order-and-completion/power-series-over-a-domain.md)

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Appendix, p. 59, paragraph immediately before Theorem A.3: the series ring in finitely many variables over an integral domain is an integral domain (referring to Lemma 2.2). The declaration concerns zero products over semirings, with any set of variables.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.instNoZeroDivisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/NoZeroDivisors.lean#L153 "MvPowerSeries.instNoZeroDivisors").
