# Ford–Fulkerson terminates on integral capacities

Let $V$ be a finite set, let $s, t \in V$ with $s \ne t$ (so $|V| \ge 2$), and let $c : V \times V \to \mathbb{R}$ be a capacity function whose values $c(u, v)$ are natural numbers (hence nonnegative). A feasible flow is a function $f : V \times V \to \mathbb{R}$ with $0 \le f(u, v) \le c(u, v)$ for all $u, v$ and $\sum_{u} f(u, v) = \sum_{w} f(v, w)$ at every $v \ne s, t$; its value is $\sum_{v} f(s, v) - \sum_{u} f(u, s)$. A residual step from $u$ to $w$ for $f$ means $f(u, w) < c(u, w)$ or $f(w, u) > 0$, and a residual $s$–$t$ walk for $f$ is a finite sequence of vertices from $s$ to $t$ whose consecutive steps are residual steps. A Ford–Fulkerson run is a sequence $f_0 = 0, f_1, f_2, \ldots$ in which, for each $i$, either no residual $s$–$t$ walk exists for $f_i$ and $f_{i+1} = f_i$, or $f_{i+1}$ is obtained from $f_i$ by augmenting along a residual $s$–$t$ path with distinct vertices, which uses at each step either a forward pair $(u, w)$ with $f_i(u, w) < c(u, w)$ or a backward pair $(w, u)$ with $f_i(w, u) > 0$, by its bottleneck, the least of the amounts $c(u, w) - f_i(u, w)$ on its forward pairs and $f_i(w, u)$ on its backward pairs, added on the forward pairs and subtracted on the backward pairs. Then there is a natural number $F^*$ such that every Ford–Fulkerson run reaches, at some index $k \le F^*$, a feasible integral flow $f_k$ of value $F^*$ whose value is at least that of every feasible flow, for which no residual $s$–$t$ walk exists, and with $f_j = f_k$ for all $j \ge k$. So the method terminates after at most $F^*$ augmentations, with an integral maximum flow.

At least two vertices and nonnegative capacities follow from $s \ne t$ and integrality, so they are derived here rather than assumed.

## Proof idea

Every intermediate flow is integral, so every bottleneck residual capacity is a positive integer and each augmentation raises the flow value by at least $1$. The value never exceeds $F^*$, so there are at most $F^*$ augmentations, and at termination no residual $s$–$t$ path exists, so the flow is maximum by the max-flow min-cut theorem.

## Remarks

That a maximum flow can be taken integral is the [Integral flow theorem](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/exists-nat-max-flow.md). For shortest augmenting paths the number of augmentations is bounded independently of the capacities, by the [Edmonds–Karp augmentation bound](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/four-mul-le-of-reachable.md) and [Edmonds–Karp terminates within $(n^3 - n)/4$ augmentations](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/exists-not-reachable-iterate-step.md).

## Expansion

Statement prerequisites:

- [Max-flow min-cut theorem](../max-flow-min-cut-theorem/max-flow-min-cut.md)

Proof prerequisites:

- [Max-flow min-cut theorem](../max-flow-min-cut-theorem/max-flow-min-cut.md)

## Sources

- L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962, Ch. I, §5–8, <https://doi.org/10.1515/9781400875184>
