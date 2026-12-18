# Varian's equity, envy and efficiency theorem

In an exchange economy every competitive equilibrium from equal incomes is envy-free and, under local nonsatiation, Pareto efficient; since such equilibria exist under standard conditions, fair allocations exist.

**Setting.** An exchange economy with agents $N=\{1,\dots,n\}$, $n\ge 2$, $m\ge 1$ goods, aggregate endowment $\omega\in\mathbb{R}^m_{+}$ and preferences $\succsim_i$ on $\mathbb{R}^m_{+}$, as in [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md). An allocation $x$ with $\sum_ix_i=\omega$ is

- envy-free if $x_i\succsim_i x_j$ for all $i,j$;
- Pareto efficient if no allocation $y$ has $y_i\succsim_i x_i$ for all $i$ and $y_i\succ_i x_i$ for some $i$;
- fair if it is envy-free and Pareto efficient.

**Theorem (Varian 1974).**

1. Every CEEI allocation is envy-free.
2. If every $\succsim_i$ is locally nonsatiated, every CEEI allocation is Pareto efficient, hence fair.
3. If $\omega\in\mathbb{R}^m_{++}$ and every $\succsim_i$ is continuous, convex and strictly monotone, a CEEI exists; in particular fair allocations exist.

**Proof idea.** In a CEEI $(x,p)$ every bundle satisfies $p\cdot x_j\le p\cdot\omega/n$, so $x_j$ is in agent $i$'s budget set and $x_i\succsim_i x_j$. Efficiency is the first welfare theorem for the economy with endowments $\omega/n$; existence is Walrasian equilibrium existence for that economy, whose endowments are strictly positive.

**Conventions.** Strict monotonicity means $y\ge z$, $y\ne z$ implies $y\succ_i z$. Envy is judged by the envying agent's own preference, with no interpersonal comparison.

## Depends on

- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Proof depends on

- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Sources

- H. R. Varian, Equity, envy, and efficiency, Journal of Economic Theory 9 (1974), 63–91: [doi:10.1016/0022-0531(74)90075-1](https://doi.org/10.1016/0022-0531(74)90075-1).
