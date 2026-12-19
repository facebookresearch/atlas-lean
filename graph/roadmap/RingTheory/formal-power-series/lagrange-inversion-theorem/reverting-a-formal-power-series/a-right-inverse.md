# Substituting the constructed reverse into a series

Let $P\in R[[X]]$ over a commutative ring with identity. Assume $P(0)=0$ and that the coefficient of $X$ in $P$ is a unit. Let $u$ be that coefficient and write $[X^n]F$ for the coefficient of $X^n$ in a series $F$. The reversion series $Q_P=\sum_{n\ge0}q_nX^n$ is defined by $q_0=0$, $q_1=u^{-1}$ and, for $n\ge2$, $q_n=-u^{-1}[X^n]P\bigl(\sum_{j<n}q_jX^j\bigr)$. Then

$$P(Q_P(X))=X.$$

The inner series is $Q_P$; the composition on this page is not the product $P\,Q_P$.

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7, Theorem 3.4, pp. 9–10, for the composition identity for a series of order one over a field. The result over a commutative ring uses a unit linear coefficient.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.subst_substInvOfIsUnit_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Substitution.lean#L585 "PowerSeries.subst_substInvOfIsUnit_right").
