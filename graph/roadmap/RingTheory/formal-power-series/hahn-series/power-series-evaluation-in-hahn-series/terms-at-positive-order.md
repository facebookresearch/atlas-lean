# The terms of a power series at a positive-order Hahn series

Let $R$ be a commutative ring with identity, $V$ a commutative $R$-algebra, and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. The order of a nonzero Hahn series is its least supported exponent; the zero series has order $+\infty$. For $f=\sum_{n\geq0}a_nX^n\in R[[X]]$ and a Hahn series $x\in V[[t^\Gamma]]$ of strictly positive order, the summable family used to evaluate $f$ has $n$th term

$$F_x(f)_n=a_n\mathbin{\cdot}x^n\qquad(n\geq0).$$

The dot denotes the scalar action through $R\to V$.

## Related results

- [Formal summability of a family of Hahn series](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/summable-family.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), 9 December 2008, §3.4, p. 8, in the paragraph before Corollary 16, for substituting infinitesimal generalized series with a common coefficient ring. The statement with coefficients acting through $R\to V$ is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L59 "HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos").
