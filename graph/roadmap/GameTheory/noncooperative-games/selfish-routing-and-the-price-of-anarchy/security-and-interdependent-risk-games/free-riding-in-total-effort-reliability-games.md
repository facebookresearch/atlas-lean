# Free riding in total-effort reliability games

In a [system reliability game](varians-system-reliability-games.md) with finitely many agents, at least one, and the total-effort technology, let the reliability $P$ be strictly concave and differentiable on $[0, \infty)$. Call an effort profile $y$ *socially optimal* if it minimizes the sum $\sum_i \bigl(v_i\,(1 - P(\sum_j y_j)) + c_i y_i\bigr)$ of the agents' expected costs over all effort profiles. Then for every [pure Nash equilibrium](../../../not-yet-classified/part-02/strategic-game/is-nash.md) $x$ and every [socially optimal profile](../is-social-optimum.md) $y$,

$$\sum_i x_i \le \sum_i y_i,$$

with strict inequality when there are at least two agents and $\sum_i y_i > 0$.

## Sources

- Hal R. Varian, "System Reliability and Free Riding", Economics of Information Security, Springer, 2004; numbering of the author's copy of 30 November 2004: §2 (the model) and §4.1 (Fact 3). The source treats two agents and maximizes the social payoff; the statement for any finite number of agents, with the social optimum as a minimum of total expected cost, is derived here.
