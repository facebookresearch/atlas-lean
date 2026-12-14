# Swap regret bounds the time-averaged weight on ε-strictly dominated actions

Let $G$ be a [finite game](../../../not-yet-classified/part-02/strategic-game/strategic-game.md), with real payoffs, played as a cost-minimization game (costs are the negated payoffs) for $T > 0$ rounds with mixed profiles $p^1, \dots, p^T$. In round $t$, player $i$'s expected-cost vector gives each action $a$ its expected cost $\ell^t(a)$ against the other players' mixed strategies $p^t_j$, and player $i$'s [swap regret](../../no-regret-dynamics/external-and-swap-regret/swap-regret.md) is $\sum_t \sum_a p^t_i(a)\, \ell^t(a)$ minus the least value of $\sum_t \sum_a p^t_i(a)\, \ell^t(\delta(a))$ over the maps $\delta : S_i \to S_i$. Suppose this swap regret is at most $R$. If every action in a set $D \subseteq S_i$ is [$\varepsilon$-strictly dominated by a mixed strategy](strict-weak-and-strict-dominance-by-mixed-strategies.md) with $\varepsilon > 0$, then

$$
\frac{1}{T} \sum_{t=1}^{T} \sum_{a \in D} p^t_i(a) \le \frac{R}{\varepsilon T}.
$$

## Sources

- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", Algorithmic Game Theory, Cambridge University Press, 2007. Numbering of the authors' version posted on A. Blum's page: §4.4, the definition of ε-dominated actions and Theorem 4.13. The source's losses take values in $[0, 1]$ and the other players may play any joint distribution in each round; it states the bound for the set of all ε-dominated actions. The bound for every set of such actions, with real costs and independent mixed strategies of the other players, is derived here.
