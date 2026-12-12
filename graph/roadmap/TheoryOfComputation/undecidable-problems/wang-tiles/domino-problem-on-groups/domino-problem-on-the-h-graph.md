# The domino problem is undecidable on the Barbieri–Sablik H-graph

No algorithm decides whether a finite tileset tiles the Barbieri–Sablik H-graph.

**Theorem (Bartholdi).** The [domino problem](domino-problem-on-schreier-graphs.md) of the
[Barbieri–Sablik $H$-graph](barbieri-sablik-h-graph.md) is undecidable: there is no algorithm that, given a finite
set $B$ of colors and a tileset $\Theta \subseteq B \times \{x, y, z\} \times B$, halts and says whether some
coloring $\tau$ of $\mathbb{N} \times \mathbb{Z}$ has $(\tau(p), a, \tau(a \cdot p)) \in \Theta$ for every vertex
$p$ and every generator $a$. This is the unseeded problem, with no color prescribed at any vertex.

## Proof sketch

A tileset with a unique tiling, imposed without marking a root, decorates the graph with clusters joined by real
and by imaginary edges; identifying the pairs of incoming double arrows at every 3-cluster makes the quotient a
tiling of the hyperbolic horoball by triangles and squares, and the domino problem is undecidable there. The route
through the [seeded simulation of the horoball](h-graph-simulates-the-hyperbolic-horoball.md) is not the one taken,
since the sunny-side-up on this graph is not sofic.

## Depends on

- [The Barbieri–Sablik H-graph](barbieri-sablik-h-graph.md)
- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The domino problem of the hyperbolic plane is undecidable](../tilings-of-the-hyperbolic-plane/the-domino-problem-of-the-hyperbolic-plane-is-un.md)

## Expansion

This page becomes ready once:

- The unseeded cluster construction on the $H$-graph, whose unique tiling has its edges forming a graph
  quasi-isometric to the tiling of the hyperbolic horoball by right-angled pentagons, from Section 5.2 of the
  source, after Lemma 5.4 (proof prerequisite; not yet stated).
- Undecidability of the domino problem on the horoball tiling by triangles and squares, or by pentagons, which the
  source invokes as classical and credits to Kari and to Margenstern. The page linked above as a proof
  prerequisite states undecidability for the heptagonal tiling $\{7, 3\}$ of the whole plane; the source's own
  remark that a triangle and a neighbouring square make a pentagon relates its two forms to each other, not to
  that page's (proof prerequisite and source check; not yet stated).
- The equivalence of the tileset and the pattern formulations of the domino problem (Lemma 2.1 of the source),
  which the cluster construction uses, as a page of its own rather than a sentence on the definition page
  ([the domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)) (statement prerequisite; not yet
  stated).

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): Theorem C, stated in Section 1.2 and proved in Section 5.2, with Lemma 5.4 and the construction after it, and the paragraph of that proof invoking undecidability on the hyperbolic plane.
