# Aumann: common knowledge of rationality implies backward induction

In finite games of perfect information without payoff ties, if it is common knowledge that every player is rational at every one of her decision nodes, then every player follows the backward induction strategy.

**Setting.** A finite game of perfect information without chance moves, generic in the sense that no player receives the same payoff at two distinct terminal nodes; $b$ denotes its unique backward induction strategy profile. A knowledge system consists of a finite state space $\Omega$, a partition $\mathcal{K}_i$ of $\Omega$ for each player with knowledge operator $K_i$, and a strategy map $\omega\mapsto s(\omega)$ with each $s_i$ measurable with respect to $\mathcal{K}_i$. For a vertex $v$ of player $i$, $h_i^v(s)$ is $i$'s payoff from the play starting at $v$ under $s$. Player $i$ is rational at $\omega$ if there is no vertex $v$ of $i$ and strategy $t_i$ with

$$
\omega\in K_i\big(\{\omega':h_i^v(t_i,s_{-i}(\omega'))>h_i^v(s(\omega'))\}\big).
$$

Let $\mathrm{R}$ be the event that all players are rational and $\mathrm{CK}(\mathrm{R})$ the event that $\mathrm{R}$ is common knowledge.

**Theorem (Aumann 1995).**

$$
\mathrm{CK}(\mathrm{R})\subseteq\{\omega\in\Omega:s(\omega)=b\}.
$$

In particular, at every state where rationality is common knowledge the backward induction outcome is played.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Induct on the height of vertices: at a vertex $v$ whose successors are terminal, rationality and genericity force $s_i(\omega)$ at $v$ to equal $b_i$ at $v$ throughout $\mathrm{CK}(\mathrm{R})$.
- Since $\mathrm{CK}(\mathrm{R})$ is a union of cells of every partition, each player knows within it that others play $b$ below $v$.
- At a higher vertex, any $t_i$ deviating from $b_i$ is known to yield a strictly lower payoff from $v$, so rationality forces $b_i$ there.

## Sources

- Aumann, R. J. (1995). Backward induction and common knowledge of rationality. Games and Economic Behavior 8, 6-19. [doi:10.1016/s0899-8256(05)80015-6](https://doi.org/10.1016/s0899-8256(05)80015-6)
