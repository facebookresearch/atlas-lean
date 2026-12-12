# The H-graph simulates the hyperbolic horoball

A tileset on the Barbieri–Sablik H-graph marks out a copy of a horoball tiling of the hyperbolic plane inside it.

Let $\Gamma$ be the [Barbieri–Sablik $H$-graph](barbieri-sablik-h-graph.md), rooted at $(0, 0)$, with tilesets and
tilings as for the [domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md). The *hyperbolic
horoball* is the graph $\Delta$ with vertex set $\{(2^{s+1} - 1, 2^s n) : s \ge 0,\ n \in \mathbb{Z}\}$, with an
edge between $(2^{s+1} - 1, 2^s \cdot 2n)$ and $(2^{s+2} - 1, 2^{s+1} n)$ and an edge between
$(2^{s+1} - 1, 2^s n)$ and $(2^{s+1} - 1, 2^s(n + 1))$; after a rotation by a right angle it is the tiling of the
horoball $\{\Im(z) \ge 1\}$ of the hyperbolic plane by pentagons with euclidean-straight sides and angles
$90^\circ, 90^\circ, 90^\circ, 90^\circ, 180^\circ$.

**Proposition (Bartholdi).** The graph $\Gamma$, rooted at $(0, 0)$, simulates $\Delta$: a tileset on $\Gamma$ has a
unique tiling, which singles out the vertices of $\Delta$ together with its edges, so that every instance of the
domino problem on $\Delta$ becomes an instance of the domino problem on $\Gamma$.

## Depends on

- [The Barbieri–Sablik H-graph](barbieri-sablik-h-graph.md)
- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)

## Proof depends on

- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): the definition of the hyperbolic horoball and Proposition 5.3 with its proof, in Section 5.2.
