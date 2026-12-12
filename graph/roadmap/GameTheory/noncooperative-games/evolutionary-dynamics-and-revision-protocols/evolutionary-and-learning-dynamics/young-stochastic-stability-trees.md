# Young's evolution of conventions

Young characterized the stochastically stable states of regular perturbed Markov processes by minimum-resistance rooted trees and applied this to adaptive play: conventions emerge in weakly acyclic games and risk-dominant conventions are selected in 2x2 coordination games.

**Setting.** Let $(P^\varepsilon)$ be a regular perturbed Markov process on a finite set $Z$ with resistances $r(z,z')$, and let $E_1,\dots,E_K$ be the recurrent classes of $P^0$. Let $r_{kl}$ be the least total resistance of a path from $E_k$ to $E_l$. An $l$-tree is a set of $K-1$ directed edges on $\{1,\dots,K\}$ in which every $k\ne l$ has a unique directed path to $l$; the stochastic potential of $E_l$ is the minimum over $l$-trees of the sum of $r_{kk'}$ over its edges.

Adaptive play in a finite $n$-player game uses memory $m$ and sample size $s$ with $1\le s\le m$: each period every player samples $s$ of the last $m$ profiles and plays a best reply to the sampled opponent frequencies (ties broken with positive probabilities), and with probability $\varepsilon$ instead picks an action uniformly at random. A convention is a state consisting of $m$ repetitions of one strict Nash equilibrium. The game is weakly acyclic if from every profile some path of unilateral best-reply switches reaches a strict Nash equilibrium; $L_G$ is the maximum over profiles of the shortest such length.

**Theorem (Young 1993).**

- $\mu^0=\lim_{\varepsilon\to 0}\mu^\varepsilon$ exists and is stationary for $P^0$, and the stochastically stable states are exactly the states in recurrent classes of $P^0$ with minimum stochastic potential.
- In a weakly acyclic game with $s\le m/(L_G+2)$, unperturbed adaptive play converges almost surely to a convention, and the stochastically stable states of perturbed adaptive play are conventions.
- In a two-player 2x2 game with two strict Nash equilibria, one strictly risk dominant, if $s$ is sufficiently large and $s/m$ sufficiently small then the unique stochastically stable state is the risk-dominant convention.

## Depends on

- [Stochastically stable state](stochastically-stable-state.md)

## Proof depends on

None.

## Expansion

- Markov chain tree theorem: $\mu^\varepsilon(z)$ is proportional to the sum over $z$-trees of products of transition probabilities; regularity makes each tree's weight of order $\varepsilon$ to its total resistance.
- Collapse zero-resistance moves within basins to reduce trees on states to trees on recurrent classes.
- With $s\le m/(L_G+2)$ a positive-probability sampling sequence follows a shortest best-reply path and then fills the memory, so conventions are absorbing and reached.
- For 2x2 games compare the minimum numbers of mistakes needed to tip each convention, which scale with the risk-dominance thresholds times $s$.

## Sources

- Young, H. P. (1993). The evolution of conventions. Econometrica 61, 57-84. [doi:10.2307/2951778](https://doi.org/10.2307/2951778)
