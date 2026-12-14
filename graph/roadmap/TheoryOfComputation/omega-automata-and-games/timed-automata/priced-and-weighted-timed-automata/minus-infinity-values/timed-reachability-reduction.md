# Timed reachability as a minus-infinity value problem

Consider a turn-based timed reachability game in the bounded-clock model of [weighted timed games](../weighted-timed-games.md), with initial location $\ell_0$ and all clocks initially zero. Min wins if Min has a strategy under which every play reaches a target. Form a weighted timed game $G$ on the same arena, with the same ownership, guards, resets and targets. Give every edge discrete weight $1$, every location weight rate $0$, and every target configuration final weight $-\infty$.

Min wins the original reachability game from $(\ell_0,\mathbf 0)$ if and only if $\operatorname{Val}_G(\ell_0,\mathbf 0)=-\infty$.

## Depends on

- [Weighted timed games](../weighted-timed-games.md)
- [The minus-infinity value problem](minus-infinity-value-problem.md)

## Proof depends on

None beyond the reachability objective and payoff definitions.

## Sources

- D. Busatto-Gaston, B. Monmege and P.-A. Reynier, [“Optimal controller synthesis for timed systems”](https://arxiv.org/pdf/2104.12577v5), *Logical Methods in Computer Science* 19(1):20 (2023), §3.1, pp. 20:25–20:26, the reachability reduction for Proposition 3.11 (the choice of final weight $-\infty$).
