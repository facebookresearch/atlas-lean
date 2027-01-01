# Blossom contraction in Edmonds' matching algorithm

Let $M$ be a matching of a finite simple graph $G$. Root paths in an alternating forest and
stems of flowers both follow the convention in [Alternating path from a missed vertex](../alternating-path-levels/is-free-alternating-path.md).
Unlike an [Augmenting path](../berge-s-lemma/is-augmenting-walk.md), a stem has even length and
can consist of the base alone.

For a blossom $B$, the graph $G/B$ is obtained by
[Contracting the complement of a vertex set](../../../paths-cycles-connectivity/fleischner-s-theorem/contract-outside.md)
with $D = V(G) \setminus V(B)$. Write $\beta$ for the new vertex. The edges of $M/B$ are the
images of the edges in $M \setminus E(B)$. In particular, a matching edge from the base to a
vertex outside $B$ becomes an edge from $\beta$ to that vertex.

- [Alternating forest of a matching](is-matching-forest.md)
- [Outer and inner vertices of a matching forest](has-forest-parity.md)
- [Unique parity in an alternating forest](exists-unique-forest-parity.md)
- [Blossom of a matching](is-matching-blossom.md)
- [Base of a blossom](is-blossom-base.md)
- [Flower with an alternating stem](is-matching-flower.md)
- [Contracted matching of a blossom](blossom-contraction.md)
- [Uniqueness of the blossom base](exists-unique-blossom-base.md)
- [Matching after shrinking a blossom](blossom-contraction-is-matching.md)
- [Size of a matching after blossom contraction](blossom-contraction-edge-count.md)

## Sources

- J. Edmonds, "Paths, trees, and flowers", Canadian Journal of Mathematics 17 (1965).
- L. Lovasz, M. D. Plummer, "Matching Theory", Annals of Discrete Mathematics 29, North-Holland (1986).
