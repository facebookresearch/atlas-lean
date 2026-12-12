# The domino problem is undecidable on the long range graph

No algorithm decides whether a finite tileset tiles the long range graph.

**Theorem (Bartholdi).** The [domino problem](domino-problem-on-schreier-graphs.md) of the
[long range graph](long-range-graph.md) is undecidable: there is no algorithm that, given a finite set $B$ of colors
and a tileset $\Theta \subseteq B \times \{t, u\} \times B$, halts and says whether some coloring
$\tau : \mathbb{Z} \to B$ has $(\tau(x), a, \tau(a \cdot x)) \in \Theta$ for every vertex $x$ and every generator
$a \in \{t, u\}$. The statement is about the unseeded problem on this one fixed graph, the Schreier graph of the
orbit of $0^\infty$; nothing is claimed about the other orbits of the group.

## Proof sketch

The domino problem of the octant reduces to the seeded problem on the graph, through the tiling that simulates an
octant, and the seeded problem reduces back to the unseeded one, through soficity of the sunny-side-up at the
origin.

## Depends on

- [The long range graph](long-range-graph.md)
- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The domino problem is undecidable on the octant](domino-problem-on-the-octant.md)
- [A seeded tiling of the long range graph simulates an octant](long-range-graph-simulates-an-octant.md)
- [The sunny-side-up is sofic on the long range graph](sunny-side-up-is-sofic-on-the-long-range-graph.md)
- [A sofic sunny-side-up makes the seeded and unseeded domino problems equivalent](seeded-and-unseeded-domino-problems.md)

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): Theorem B, stated in Section 1.2 and proved in Section 5.1, with the remark after its proof on the other orbits.
