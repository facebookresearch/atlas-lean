# Monderer-Samet approximating common knowledge with common beliefs

Common p-belief with p near one is a good substitute for common knowledge: a Nash equilibrium of the commonly known game can be played wherever its payoffs are common p-belief, forming an approximate equilibrium of the incomplete-information game.

**Setting.** A finite game $G=(I,(A_i),(g_i))$ and an incomplete-information game on a countable $\Omega$ with prior $P$, partitions $\Pi_i$ with cells of positive probability, and payoffs $u_i(a,\omega)$ with $|u_i|\le C$, where $C>0$ also bounds $|g_i|$. Let $E=\{\omega:u_i(\cdot,\omega)=g_i\ \text{for all}\ i\}$ and $C^p(E)$ the [common p-belief](common-p-belief.md) event. A profile of $\Pi_i$-measurable mixed strategies is an interim $\varepsilon$-equilibrium if no player gains more than $\varepsilon$ by deviating at any cell.

**Theorem (Monderer-Samet 1989).** Let $\alpha$ be a Nash equilibrium of $G$, $\varepsilon>0$ and $p\in(0,1]$ with $4C(1-p)<\varepsilon$. Then there is an interim $\varepsilon$-equilibrium $\beta$ of the incomplete-information game with

$$
\beta(\omega)=\alpha\quad\text{for all }\omega\in C^p(E).
$$

In particular, if $P(C^p(E))\ge 1-\delta$, the equilibrium $\alpha$ is played with probability at least $1-\delta$.

## Depends on

- [Common p-belief](common-p-belief.md)

## Proof depends on

None.

## Expansion

- Let $F_i$ be the union of player $i$'s cells meeting $C^p(E)$; fix $\beta_i=\alpha_i$ on these cells. On other cells choose an equilibrium of the restricted game.
- On every cell in $F_i$, each of $E$ and $C^p(E)$ has conditional probability at least $p$, so their intersection has conditional probability at least $2p-1$. On this intersection opponents play $\alpha_{-i}$ and payoffs are $g$. Every deviation on a constrained cell thus gains at most $4C(1-p)<\varepsilon$. It cannot gain on an unconstrained cell.

## Sources

- Monderer, D., and Samet, D. (1989). Approximating common knowledge with common beliefs. Games and Economic Behavior 1, 170-190. [doi:10.1016/0899-8256(89)90017-1](https://doi.org/10.1016/0899-8256(89)90017-1)
