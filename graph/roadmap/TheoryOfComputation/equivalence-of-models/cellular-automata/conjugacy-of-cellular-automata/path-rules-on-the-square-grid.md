# Path rules on the square grid

Let $A$ be a finite alphabet, $\rho\ge0$, and let $\delta:A^{[-\rho,\rho]^2}\to\{0,e_1,-e_1,e_2,-e_2\}$ be a map, where $e_1,e_2$ are the unit vectors of $\mathbb Z^2$. For a configuration $c\in A^{\mathbb Z^2}$ and a cell $p\in\mathbb Z^2$ let $\delta_c(p)$ be the value of $\delta$ at the pattern $u\mapsto c_{p+u}$ on $[-\rho,\rho]^2$. If $\delta_c(p)\ne0$, put $S_c(p)=p+\delta_c(p)$; otherwise $S_c(p)$ is not defined.

**Definition.** $\delta$ is a *path rule* if for every $c$ the partial map $S_c$ is injective. The *paths* of $c$ are then the classes of cells that are joined by steps $p\to S_c(p)$. So every cell lies on exactly one path, which may consist of this cell only. A path is *infinite* if it has infinitely many cells. The path rule is *acyclic* if no path of any $c$ is a cycle $p_1\to p_2\to\dots\to p_k\to p_1$.

1. An algorithm decides whether a given map $\delta$ is a path rule.
2. Let $\delta$ be an acyclic path rule. Then every finite path has the form $p_1\to\dots\to p_k$ with different cells, a first cell $p_1$ without a predecessor and a last cell $p_k$ without a successor.
3. Let $\delta$ be an acyclic path rule for which no configuration has an infinite path. Then there is an $L$ such that no path of any configuration has more than $L$ cells.
4. Let $\delta$ be an acyclic path rule, and suppose that for every $k$ some configuration has a path with at least $k$ cells. Then some configuration has a path that is infinite in both directions, $\dots\to p_{-1}\to p_0\to p_1\to\cdots$.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md), for configurations and their topology

## Proof depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md), for the compactness of the space of configurations

## Expansion

Compare the notion with the orientations of the full shift and their valid paths in the article cited below.

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531); in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), Section 5.1, pp. 14–17: background, for orientations and their valid paths.

The definition in this form and the proofs are derived here.
