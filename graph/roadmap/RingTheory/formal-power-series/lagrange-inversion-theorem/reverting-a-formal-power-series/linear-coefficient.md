# The linear coefficient of the reversion series

Let $R$ be a commutative ring with identity, let $P\in R[[X]]$, and suppose $u=[X]P$ is a unit of $R$. For the reversion series $Q_P$ constructed by the coefficient recursion,

$$[X]Q_P=u^{-1}.$$

This identity does not require $P(0)=0$. It identifies a coefficient of the construction; it is not by itself an assertion that substituting $Q_P$ into $P$ gives $X$.

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7, Theorem 3.4, proof on p. 10, for the inverse linear coefficient when $R$ is a field and $P$ has order one. The unrestricted constant term in the coefficient identity is part of the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.coeff_one_substInvOfIsUnit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Substitution.lean#L579 "PowerSeries.coeff_one_substInvOfIsUnit").
