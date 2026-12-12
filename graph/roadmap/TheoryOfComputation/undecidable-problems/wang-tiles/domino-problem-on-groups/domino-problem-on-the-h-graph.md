# The domino problem is undecidable on the Barbieri–Sablik H-graph

No algorithm decides whether a finite tileset tiles the Barbieri–Sablik H-graph.

**Theorem (Bartholdi).** The [domino problem](domino-problem-on-schreier-graphs.md) of the
[Barbieri–Sablik $H$-graph](barbieri-sablik-h-graph.md) is undecidable: there is no algorithm that, given a finite
set $B$ of colors and a tileset $\Theta \subseteq B \times \{x, y, z\} \times B$, halts and says whether some
coloring $\tau$ of $\mathbb{N} \times \mathbb{Z}$ has $(\tau(p), a, \tau(a \cdot p)) \in \Theta$ for every vertex
$p$ and every generator $a$.

The proof marks out a copy of the hyperbolic horoball inside the graph, identifies the clusters its double arrows
join so that the quotient is a tiling of the horoball by triangles and squares, and invokes the classical
undecidability of the domino problem of the hyperbolic plane, which the source states for tilings by pentagons and
the page linked below states for the heptagonal tiling $\{7, 3\}$.

## Depends on

- [The Barbieri–Sablik H-graph](barbieri-sablik-h-graph.md)
- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The H-graph simulates the hyperbolic horoball](h-graph-simulates-the-hyperbolic-horoball.md)
- [The domino problem of the hyperbolic plane is undecidable](../tilings-of-the-hyperbolic-plane/the-domino-problem-of-the-hyperbolic-plane-is-un.md)

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): Theorem C, stated in Section 1.2 and proved in Section 5.2, with the paragraph of that proof invoking undecidability on the hyperbolic plane.
