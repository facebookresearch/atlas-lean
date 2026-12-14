# A seeded tiling of the long range graph simulates an octant

One tileset on the long range graph has a single tiling with a prescribed color at the origin, and that tiling marks
out a grid octant inside the graph.

Let $\Gamma$ be the [long range graph](long-range-graph.md), with generators $t$ and $u$, and let tilesets, tilings
and the space $X_\Theta$ of tilings be as for the
[domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md).

The *octant* is $\{(n, m) \in \mathbb{N}^2 : m < n\}$, each point joined to its horizontal neighbours
$(n \pm 1, m)$ and its vertical neighbours $(n, m \pm 1)$ that lie in it; the diagonal points $(n, n)$ are not in
it, so $(n, n - 1)$ has no upward neighbour. An instance of its domino problem is a finite set $B$ of colors and a
tileset $\Theta \subseteq B \times \{S, E, N, W\} \times B$, and a solution is a coloring of the octant whose
adjacent points match along those four directions.

**Proposition (Bartholdi).** There are a finite set $B_0$ of colors, a tileset
$\Theta_0 \subseteq B_0 \times \{t, u\} \times B_0$ and a color $b_0 \in B_0$ such that $X_{\Theta_0}$ contains
exactly one tiling $\tau$ with $\tau(0) = b_0$, and that tiling simulates a grid: the vertices it marks with a
distinguished color are the integers $2^n + 2^m$ with $n > m \ge 0$, one for each point $(n, m)$ of the octant,
the horizontal edge from $(n, m)$ to $(n \pm 1, m)$ is realized by following $u^{\pm 1}$ from the marked vertex of
$(n, m)$ to the next marked vertex, and the vertical edge from $(n, m)$ to $(n, m \pm 1)$, where that point lies
in the octant, by following $t^{\pm 1}$ the same way. Consequently the domino problem on the octant reduces to the
seeded domino problem on $(\Gamma, 0)$.

Following $t$ from the diagonal point $(n, n - 1)$, marked by $2^n + 2^{n-1}$, reaches $2^{n+1} + 1$, the mark of
$(n + 1, 0)$, which is not a vertical neighbour of $(n, n-1)$ in the octant; that segment crosses the vertex
$2^{n+1}$, a power of two. The reduction therefore lets the vertical colors pass unchecked through a vertex marked
as a power of two, which is how the source's construction keeps the octant's missing upward edges at the diagonal
from being imposed.

## Proof sketch

Dominoes impose successive layers of colors: the origin, then the signs, then the powers of two, then the parity of
the strips between them, then the integers $2^n + 2^m$. An instance of the domino problem on the octant then
becomes a seeded instance on $\Gamma$: colors are carried in further layers, non-marked vertices propagate a
horizontal color along $u$-edges and a vertical color along $t$-edges, marked vertices check the propagated colors
against the octant instance, and the vertical constraint is dropped as a propagation crosses a vertex marked as a
power of two.

## Depends on

- [The long range graph](long-range-graph.md)
- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)

## Proof depends on

None.

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): Proposition 5.1 with its proof and the paragraph after it, in Section 5.1.
