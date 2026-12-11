# The worst-case polynomial-time winning-region question

Let a finite directed graph have its vertices partitioned between Max and Min, at least one outgoing edge at every vertex, and a signed integer weight $w(e)$ on each edge $e$. The owner of the current vertex chooses the next edge. A strategy can depend on the whole finite history. A starting vertex belongs to Max's winning region if Max has a strategy such that, for every Min strategy, the resulting play $e_0,e_1,\ldots$ satisfies

$$
\liminf_{T\to\infty}\frac{1}{T}\sum_{t=0}^{T-1} w(e_t)\ \ge\ 0.
$$

Is there a deterministic algorithm that outputs precisely this region on every such input, using a number of bit operations polynomial in the length of the explicitly listed graph, ownership labels and binary edge weights? A positive answer requires both correctness for all starting vertices and the worst-case bit bound, not a bound polynomial in the largest weight magnitude.

## Depends on

- [Arenas, history-dependent strategies and winning regions](../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)
- [Mean-payoff threshold objective](../quantitative-games/mean-payoff-at-least.md)

## Proof depends on

None.

## Sources

- Uri Zwick and Mike Paterson, [*The complexity of mean payoff games on graphs*](https://doi.org/10.1016/0304-3975(95)00188-3), *Theoretical Computer Science* 158 (1996), §1, pp. 343–345 (integer weights, vertex partitions, and pseudo-polynomial versus polynomial time).
- Ali Asadi, Krishnendu Chatterjee and Ruichen Luo, [*Algorithms with Smoothed Polynomial-Time Complexity for Deterministic Discounted-sum and Mean-payoff Games*](https://arxiv.org/abs/2610.14150v1), arXiv:2610.14150v1, abstract and §§1–2 (worst-case question and lower mean payoff). The status is that of the cited version, 9 October 2026.
