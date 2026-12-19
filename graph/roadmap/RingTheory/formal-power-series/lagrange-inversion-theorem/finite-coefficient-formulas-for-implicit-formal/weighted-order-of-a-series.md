# Weighted order of a multivariate series

Let $S$ be a semiring with identity, not necessarily commutative, and let $X=(X_i)_{i\in I}$ be commuting central indeterminates indexed by a set $I$. Give each $X_i$ a weight $u_i\in\mathbb N$, possibly zero. For a finitely supported exponent vector $d\in\mathbb N^{(I)}$, write $u(d)=\sum_i u_i d_i$. The **weighted order** of $f\in S[[X]]$ is

$$
v_u(f)=\min\{u(d):[X^d]f\ne0\}\in\mathbb N\cup\{\infty\},
$$

where $[X^d]f$ denotes the coefficient of $X^d$ and the minimum of the empty set is $\infty$.

## Sources

- Mathlib, [`MvPowerSeries.weightedOrder`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Order.lean#L136-L141).
