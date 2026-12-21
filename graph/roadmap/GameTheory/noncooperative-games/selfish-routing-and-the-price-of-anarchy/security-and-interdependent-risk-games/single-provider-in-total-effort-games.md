# A single provider in total-effort games

Let $I$ be a finite nonempty set of agents with decidable equality. Each agent $i$ has a positive real benefit $v_i$ and unit cost $c_i>0$ and chooses a real effort $x_i\ge 0$ to minimise

$$
v_i\left(1-P\left(\sum_{j\in I} x_j\right)\right)+c_i x_i.
$$

The reliability function $P:\mathbb R\to[0,1]$ is nondecreasing, strictly concave on $[0,\infty)$ and differentiable there, with a right derivative at zero. For each $i$, let $\bar x_i$ minimise $v_i(1-P(t))+c_i t$ over real $t\ge 0$.

Suppose $k\in I$ satisfies $v_j/c_j<v_k/c_k$ for every $j\ne k$. A profile $x$ is a pure Nash equilibrium (no agent can lower its cost by changing its effort alone) if and only if

$$
x_k=\max_{i\in I}\bar x_i,\qquad x_j=0\quad (j\ne k).
$$

This specifies a unique profile even if the maximum is zero or $k$ is the only agent.

## Sources

- Hal R. Varian, "System Reliability and Free Riding", Economics of Information Security, Springer, 2004; author's copy of November 30, 2004: §3.1. For two agents with unequal benefit-cost ratios, Varian finds a unique equilibrium in which the agent with the higher ratio supplies all the effort. The extension to other numbers of agents is derived here and proved in the linked declaration.
