# An admissible right inverse equals the constructed reverse

Let $P\in R[[X]]$ over a commutative ring with identity, write $[X^n]F$ for the coefficient of $X^n$ in a series $F$, and assume $P(0)=0$ and $u=[X]P$ is a unit. The reversion series $Q_P=\sum_{n\ge0}q_nX^n$ is defined by $q_0=0$, $q_1=u^{-1}$ and, for $n\ge2$, $q_n=-u^{-1}[X^n]P\bigl(\sum_{j<n}q_jX^j\bigr)$. Let $Q\in R[[X]]$ have nilpotent constant term: $Q(0)^m=0$ for some positive integer $m$. If

$$P(Q(X))=X,$$

then $Q=Q_P$. The nilpotence condition makes $Q$ admissible for formal substitution into $P$; it does not require the whole series $Q$ to be nilpotent.

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7, Theorem 3.4, pp. 9–10, for uniqueness within the composition group of order-one series over a field; the nilpotent-constant admissibility hypothesis over a ring is that of the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Substitution.lean#L596 "PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X").
