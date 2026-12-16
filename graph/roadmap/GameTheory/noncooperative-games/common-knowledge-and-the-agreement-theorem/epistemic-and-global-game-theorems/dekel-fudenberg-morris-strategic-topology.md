# Dekel-Fudenberg-Morris strategic topology on types

The strategic topology on universal types, the coarsest one making approximate rationalizable behavior continuous in all games, is strictly finer than the product topology, yet finite types remain dense in it.

**Setting.** A finite parameter set $\Theta$ with $|\Theta|\ge 2$, and the universal type space $T_i^*$ of coherent belief hierarchies over $\Theta$ with the product topology. For a finite game $G=(A,g)$, $g_i:A\times\Theta\to\mathbb{R}$, and $\varepsilon\ge 0$, let $S_i^\infty[t_i,G,\varepsilon]$ be the $\varepsilon$-[interim correlated rationalizable](interim-correlated-rationalizability.md) actions, defined with $\varepsilon$-best replies, and

$$
h_i(t_i\mid a_i,G)=\inf\{\varepsilon\ge 0:a_i\in S_i^\infty[t_i,G,\varepsilon]\}.
$$

The strategic topology on $T_i^*$ is the coarsest topology making every $h_i(\cdot\mid a_i,G)$ continuous.

**Theorem (Dekel-Fudenberg-Morris 2006).** The strategic topology is strictly finer than the product topology on $T_i^*$, and the set of types belonging to finite type spaces is dense in $T_i^*$ in the strategic topology.

## Depends on

- [Interim correlated rationalizability](interim-correlated-rationalizability.md)

## Proof depends on

- [Dekel-Fudenberg-Morris interim correlated rationalizability](dekel-fudenberg-morris-icr.md)

## Expansion

- Since ICR depends only on hierarchies, $h_i$ is well defined on $T_i^*$; continuity of each finite-order belief under strategic convergence gives finer-than-product.
- Strictness: electronic-mail-type sequences converge in the product topology while rationalizable behavior jumps.
- Density: approximate any universal type by finite types matching rationalizable behavior up to $\varepsilon$ in every game, using finitely many relevant belief levels for each game and a diagonal construction.

## Sources

- Dekel, E., Fudenberg, D., and Morris, S. (2006). Topologies on types. Theoretical Economics 1. Working-paper version: [Topologies on Types (SSRN, 2005)](https://doi.org/10.2139/ssrn.798944)
