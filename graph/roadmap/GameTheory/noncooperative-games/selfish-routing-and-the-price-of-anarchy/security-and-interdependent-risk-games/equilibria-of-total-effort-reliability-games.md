# Equilibria of total-effort reliability games

Let $I$ be a finite nonempty set of agents with decidable equality. Each agent $i$ chooses a real effort $x_i\ge 0$ and minimises

$$
v_i\left(1-P\left(\sum_{j\in I}x_j\right)\right)+c_i x_i,
$$

where the benefit $v_i$ and unit cost $c_i$ are positive reals. The reliability function $P:\mathbb R\to[0,1]$ is nondecreasing, strictly concave on $[0,\infty)$ and differentiable there, with a right derivative at zero. For each $i$, let $\bar x_i$ minimise $v_i(1-P(t))+c_i t$ over real $t\ge 0$.

A profile $x$ is a pure Nash equilibrium (no agent can lower its cost by changing its effort alone) if and only if both conditions hold:

- Total effort is $\sum_{i\in I} x_i=\max_{i\in I}\bar x_i$.
- For every $i$ with $x_i>0$, the ratio $v_i/c_i$ is at least $v_j/c_j$ for every $j\in I$.

The second condition allows ties and is vacuous when all efforts vanish.

## Sources

- Hal R. Varian, "System Reliability and Free Riding", Economics of Information Security, Springer, 2004; author's copy of November 30, 2004: §3.1 (Fact 1). For two agents, Varian identifies the agent with the higher benefit-cost ratio as the one determining reliability, while the other free rides. The extension to other numbers of agents is derived here and proved in the linked declaration.
