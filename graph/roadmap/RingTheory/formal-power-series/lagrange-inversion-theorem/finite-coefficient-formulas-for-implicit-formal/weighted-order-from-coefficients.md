# A lower bound on weighted order from vanishing coefficients

Let $S$ be a semiring with identity, not necessarily commutative, and let $X=(X_i)_{i\in I}$ be commuting central indeterminates indexed by a set $I$. Give each $X_i$ a weight $u_i\in\mathbb N$, possibly zero. For a finitely supported exponent vector $d\in\mathbb N^{(I)}$, write $u(d)=\sum_i u_i d_i$. For $f\in S[[X]]$ write $v_u(f)$ for the least weight of a monomial with nonzero coefficient in $f$, with $v_u(0)=\infty$.

Let $n\in\mathbb N$. If $[X^d]f=0$ for every $d$ with $u(d)<n$, then $n\leq v_u(f)$.

## Sources

- Mathlib, [`MvPowerSeries.nat_le_weightedOrder`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Order.lean#L188-L189).
