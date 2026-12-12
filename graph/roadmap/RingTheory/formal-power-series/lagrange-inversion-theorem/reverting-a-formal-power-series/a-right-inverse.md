# Substituting the constructed reverse into a series

Let $P\in R[[X]]$ over a commutative ring with identity. Assume $P(0)=0$ and that the coefficient of $X$ in $P$ is a unit. Let $Q_P$ be the reversion series obtained by the coefficient recursion with zero constant term. Then

$$P(Q_P(X))=X.$$

The inner series is $Q_P$; the composition on this page is not the product $P\,Q_P$.

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7, Theorem 3.4, pp. 9–10, for the composition identity for a series of order one over a field. The result over a commutative ring uses a unit linear coefficient.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.subst_substInvOfIsUnit_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Substitution.lean#L585 "PowerSeries.subst_substInvOfIsUnit_right").
