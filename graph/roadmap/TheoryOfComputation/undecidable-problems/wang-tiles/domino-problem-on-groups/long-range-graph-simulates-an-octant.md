# A seeded tiling of the long range graph simulates an octant

One tileset on the long range graph has a single tiling with a prescribed color at the origin, and that tiling marks
out a grid octant inside the graph.

Let $\Gamma$ be the [long range graph](long-range-graph.md), with generators $t$ and $u$, and let tilesets, tilings
and the space $X_\Theta$ of tilings be as for the
[domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md).

**Proposition (Bartholdi).** There are a finite set $B_0$ of colors, a tileset
$\Theta_0 \subseteq B_0 \times \{t, u\} \times B_0$ and a color $b_0 \in B_0$ such that $X_{\Theta_0}$ contains
exactly one tiling $\tau$ with $\tau(0) = b_0$, and that tiling simulates a grid: the vertices it marks with a
distinguished color are the integers $2^n + 2^m$ with $n > m \ge 0$, one for each point $(n, m)$ of the octant
$\{(n, m) \in \mathbb{N}^2 : m < n\}$, and the octant's two adjacency relations are realized inside $\Gamma$ by
following $u^{\pm 1}$, respectively $t^{\pm 1}$, from a marked vertex to the next marked vertex.

## Proof sketch

Dominoes impose successive layers of colors: the origin, then the signs, then the powers of two, then the parity of
the strips between them, then the integers $2^n + 2^m$. An instance of the domino problem on the octant then
becomes a seeded instance on $\Gamma$: colors are carried in further layers, non-marked vertices propagate a
horizontal color along $u$-edges and a vertical color along $t$-edges, and marked vertices check the propagated
colors against the octant instance.

## Depends on

- [The long range graph](long-range-graph.md)
- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)

## Proof depends on

- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): Proposition 5.1 with its proof and the paragraph after it, in Section 5.1.
