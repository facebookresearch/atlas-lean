# Optimal Skorokhod embedding

This card is about the optimal Skorokhod embedding problem: among stopping times $\tau$ of Brownian motion with $B_\tau$ distributed as a given centered measure $\mu$ with second moment and $E[\tau] < \infty$, minimize the expectation of a function $\gamma$ of the stopped path.

## Idea

Stopping times are treated as transport plans from Wiener space to $\mu$. Relaxed to randomized stopping times, the problem is a linear optimization over a compact set, which gives existence and a duality, and optimality is reflected in the geometry of a supporting set of stopped paths: an optimizer is carried by a set that contains no pair of a going and a stopped path ending at the same point for which swapping their futures would lower the cost. For $\gamma$ a strictly convex or concave function of time this yields the Root and Rost embeddings as hitting times of barriers and inverse barriers.

## Statements

- [Monotonicity principle for optimal Skorokhod embeddings](monotonicity-principle-for-optimal-skorokhod-embedding.md)
- [The optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md)
- [Existence of optimal Skorokhod embeddings](existence-of-optimal-skorokhod-embeddings.md)
- [Duality for the optimal Skorokhod embedding problem](duality-for-optimal-skorokhod-embedding.md)
- [Root's embedding minimizes strictly convex functions of the stopping time](root-embedding-minimizes-convex-functions-of-time.md)
- [Rost's embedding minimizes strictly concave functions of the stopping time](rost-embedding-minimizes-concave-functions-of-time.md)

## Sources

- M. Beiglböck, A. M. G. Cox and M. Huesmann, "Optimal transport and Skorokhod embedding", *Inventiones Mathematicae* 208(2):327–400, 2017, <https://doi.org/10.1007/s00222-016-0692-2>.
