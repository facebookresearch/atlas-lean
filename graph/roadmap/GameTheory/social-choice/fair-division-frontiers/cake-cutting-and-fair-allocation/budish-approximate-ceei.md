# Budish's approximate CEEI

For combinatorial assignment with arbitrary preferences over bundles, prices and almost equal budgets exist whose demands clear the market up to an error depending only on the number of goods and the maximum bundle size, with bounded-envy guarantees.

**Setting.** Agents $i\in\{1,\dots,n\}$ and $m$ indivisible goods with integer capacities $q_j\ge 0$. Agent $i$ has a set $\Psi_i\subseteq\{0,1\}^m$ of permissible bundles, containing the empty bundle, each with at most $k\ge 1$ goods, and a strict preference over $\Psi_i$. Given a budget $b_i>0$ and prices $p\in\mathbb{R}^m_{+}$, agent $i$ demands the most preferred $x_i\in\Psi_i$ with $p\cdot x_i\le b_i$. The clearing error $z\in\mathbb{R}^m$ is

$$
z_j=\begin{cases}\sum_ix_{ij}-q_j & \text{if } p_j>0,\\ \max\{\sum_ix_{ij}-q_j,0\} & \text{if } p_j=0.\end{cases}
$$

**Theorem (Budish 2011).** Let $\sigma=\min\{2k,m\}$. For every $\beta>0$, $\varepsilon>0$ and budgets $b_i\in[1,1+\beta]$ there are prices $p$ and budgets $b_i^*\in[1,1+\beta]$ with $|b_i^*-b_i|<\varepsilon$ whose demands satisfy

$$
\|z\|_2\le\tfrac12\sqrt{\sigma m}.
$$

If moreover $\beta(k-1)<1$, envy is bounded by a single good: whenever $i$ prefers $x_j$ to $x_i$, removing the most expensive good of $x_j$ leaves a bundle costing less than $b_i^*$, which $i$ does not prefer to $x_i$ if it is permissible for $i$. Budish also derives an approximate $(n+1)$-maximin-share guarantee.

## Expansion

- Perturb budgets generically so that demands are locally constant almost everywhere in price space.
- Apply a fixed-point theorem to a price-adjustment map built from convex hulls of nearby demands on a compact price cube.
- Use a Shapley-Folkman-Starr type bound to replace the convexified excess demand at the fixed point by an actual demand vector with error at most $\tfrac12\sqrt{\sigma m}$.
- An envied bundle costs more than $b_i^*\ge1$; dropping its most expensive good cuts its cost to at most $(1+\beta)(k-1)/k<1$.

## Depends on

- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Proof depends on

- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Sources

- E. Budish, The Combinatorial Assignment Problem: Approximate Competitive Equilibrium from Equal Incomes, Journal of Political Economy 119(6) (2011): [doi:10.1086/664613](https://doi.org/10.1086/664613).
