# Hylland-Zeckhauser pseudo-market equilibrium

Giving every agent the same budget of fiat money to buy probability shares of objects at market-clearing prices yields an equilibrium that exists and is ex ante Pareto efficient and envy-free in expected utility.

**Setting.** Agents $N$, $n\ge 1$, and a finite set $O$ of objects with integer capacities $q_a\ge 1$, $\sum_aq_a\ge n$. Agent $i$ has von Neumann-Morgenstern utilities $u_i\in\mathbb{R}^O$ and receives a lottery $x_i\in\Delta(O)$. A pseudo-market equilibrium is a pair $(x,p)$ with $p\in\mathbb{R}^O_{+}$ such that

- each $x_i$ maximizes $u_i\cdot y$ over $\{y\in\Delta(O):p\cdot y\le 1\}$ and, among maximizers, minimizes $p\cdot y$;
- $\sum_ix_{ia}\le q_a$ for all $a$, with equality whenever $p_a>0$.

This is an equal-budget analogue of [competitive equilibrium from equal incomes](../../fair-division-frontiers/cake-cutting-and-fair-allocation/competitive-equilibrium-equal-incomes.md) for lotteries, with free disposal and cheapest maximizers. It is not an instance of that definition, which asks for prices that give the endowment a positive value: with one agent, one object and capacity one, the price $0$ is an equilibrium price here.

**Theorem (Hylland and Zeckhauser 1979).**

1. A pseudo-market equilibrium exists.
2. Its allocation is ex ante Pareto efficient: no profile of lotteries $y$ with $\sum_iy_{ia}\le q_a$ gives every agent weakly higher and some agent strictly higher expected utility.
3. It is envy-free in expected utility: $u_i\cdot x_i\ge u_i\cdot x_j$ for all $i,j$.

## Expansion

- Existence uses the fixed-point construction of Appendix A. The unit-total constraint can make demand discontinuous at price vectors with no strictly affordable lottery. Normalize prices so at least one position is free, and use the compact convex fixed-point construction there; do not infer upper hemicontinuity from expenditure minimization.
- Efficiency: if $y$ dominates, the cheapest-bundle rule gives $p\cdot y_i\ge p\cdot x_i$ for all $i$, strictly for a strictly better agent; summing contradicts $p\cdot\sum_ix_i=\sum_ap_aq_a\ge p\cdot\sum_iy_i$.
- Envy-freeness: every $x_j$ is affordable for $i$ because budgets are equal.

## Depends on

- [Competitive equilibrium from equal incomes](../../fair-division-frontiers/cake-cutting-and-fair-allocation/competitive-equilibrium-equal-incomes.md)

## Proof depends on

- [Competitive equilibrium from equal incomes](../../fair-division-frontiers/cake-cutting-and-fair-allocation/competitive-equilibrium-equal-incomes.md)

## Sources

- Original paper: A. Hylland, R. Zeckhauser, The efficient allocation of individuals to positions, Journal of Political Economy 87 (1979), 293–314.
- Related later work implementing pseudo-market outcomes as lotteries: E. Budish, Y.-K. Che, F. Kojima, P. Milgrom, Designing Random Allocation Mechanisms: Theory and Applications, American Economic Review 103 (2013), 585–623: [doi:10.1257/aer.103.2.585](https://doi.org/10.1257/aer.103.2.585).
