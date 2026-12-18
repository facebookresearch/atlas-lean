# A seeded tiling of the H-graph simulates the hyperbolic horoball

A tileset on the Barbieri–Sablik H-graph has a single tiling with a prescribed color at the origin, and that tiling
marks out a copy of a horoball tiling of the hyperbolic plane inside the graph.

Let $\Gamma$ be the [Barbieri–Sablik $H$-graph](barbieri-sablik-h-graph.md), rooted at $(0, 0)$, with tilesets and
tilings as for the [domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md). The *hyperbolic
horoball* is the graph $\Delta$ with vertex set $\{(2^{s+1} - 1, 2^s n) : s \ge 0,\ n \in \mathbb{Z}\}$, with an
edge between $(2^{s+1} - 1, 2^s \cdot 2n)$ and $(2^{s+2} - 1, 2^{s+1} n)$ and an edge between
$(2^{s+1} - 1, 2^s n)$ and $(2^{s+1} - 1, 2^s(n + 1))$; after a rotation by a right angle it is the tiling of the
horoball $\{z : \operatorname{Im} z \ge 1\}$ of the hyperbolic plane by pentagons with euclidean-straight sides and angles
$90^\circ, 90^\circ, 90^\circ, 90^\circ, 180^\circ$.

**Proposition (Bartholdi).** There are a finite set $B_0$ of colors, a tileset
$\Theta_0 \subseteq B_0 \times \{x, y, z\} \times B_0$ and a color $a_0 \in B_0$ such that $X_{\Theta_0}$ contains
exactly one tiling $\tau$ with $\tau(0, 0) = a_0$, and that tiling singles out the vertices of $\Delta$ together
with its edges. Consequently the domino problem on $\Delta$ reduces to the seeded domino problem on
$(\Gamma, (0, 0))$. The statement is about the seeded problem on $\Gamma$: the sunny-side-up $S_{(0,0)}$ at the
root is not sofic on $\Gamma$ (Lemma 5.4 of the source), so the seed cannot be dropped by the route that works on the
[long range graph](sunny-side-up-is-sofic-on-the-long-range-graph.md).

## Depends on

- [The Barbieri–Sablik H-graph](barbieri-sablik-h-graph.md)
- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)

## Proof depends on

None.

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): the definition of the hyperbolic horoball and Proposition 5.3, whose proof fixes the color $a_0$ at the origin and ends with the seeded tiling problem, and Lemma 5.4, that the sunny-side-up on $\Gamma$ is not sofic, all in Section 5.2.
