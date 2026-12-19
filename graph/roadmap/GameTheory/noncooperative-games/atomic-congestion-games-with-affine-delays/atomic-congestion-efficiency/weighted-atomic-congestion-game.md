# Weighted atomic congestion game

Let finitely many players $i$ have nonnegative real weights $w_i$ and strategy sets $S_i$, a strategy $a \in S_i$
selecting a finite set $R_i(a)$ of resources as in a [congestion game](../../potential-games/congestion-game.md), and
let each resource $e$ have a latency $\ell_e : [0, \infty) \to \mathbb{R}$. In the *weighted atomic congestion game*,
the [load](../../weighted-congestion-games/weighted-load.md) of a resource $e$ under a profile $s$ is
$L_e(s) = \sum_{i : e \in R_i(s_i)} w_i$, which is $0$ for a resource no player selects, and player $i$ pays its weight
times the latencies of its selected resources at their loads:

$$
c_i(s) = w_i \sum_{e \in R_i(s_i)} \ell_e(L_e(s)).
$$

The [social cost](../../weighted-congestion-games/weighted-social-cost.md) of $s$ is $\sum_e L_e(s)\, \ell_e(L_e(s))$
over the resources that some player selects, so a resource no player selects contributes $0$ whatever $\ell_e(0)$ is.

## Related topics

- [Unit weights recover ordinary player costs](../../weighted-congestion-games/weighted-cost-one.md)
- [Weighted social cost as total player cost](../../weighted-congestion-games/weighted-social-cost-eq-sum-weighted-cos.md)

## Sources

- Noam Nisan, Tim Roughgarden, Eva Tardos and Vijay V. Vazirani, "Algorithmic Game Theory", Cambridge University Press, 2007.
- Baruch Awerbuch, Yossi Azar and Amir Epstein, "The Price of Routing Unsplittable Flow", SIAM Journal on Computing 42(1) (2013), 160–177 (preliminary version in Proceedings of the 37th Annual ACM Symposium on Theory of Computing, 2005): §2.2 (weighted loads and the latency of a player, with paths in place of resource sets; the source's latency of a player is not multiplied by its weight) and Definition 2.4 (the social cost, for pure profiles).
