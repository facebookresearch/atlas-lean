# Separability bounds the confining game

Fix $r\in\mathbb N$ and a class $\mathcal C$ of simple undirected graphs.
Suppose every graph satisfying all first-order graph sentences true throughout
$\mathcal C$ is $r$-separable. Then some $k\in\mathbb N$ suffices for Flipper
to win the radius-$r$ confining game with quantifier-free definable separation
on every nonempty $G\in\mathcal C$, marking one vertex per move.

## Depends on

- [Separability in elementary graph extensions](separability-in-elementary-extensions.md)
- [The confining game with quantifier-free definable separation](confining-game-with-definable-separation.md)

## Proof depends on

- [Compactness theorem for first-order logic](../../../../Logic/model-theory/compactness-theorem-for-first-order-logic.md)
- [The confining game is described by first-order formulas](../infinite-plays-of-the-confining-game/the-confining-game-is-first-order.md)
- [Diagonal Embedding](../../../../Logic/model-theory/categoricity-and-stability/diagonal-embeddings-into-ultrapowers/diagonal-embedding.md), the elementary embedding of a graph into its ultrapower
- [Countably indexed ultrapowers are $\aleph_1$-saturated](../../../../Logic/model-theory/categoricity-and-stability/diagonal-embeddings-into-ultrapowers/exists-realize-of-forall-exists.md)
- [An infinite confining play with a survivor outside the marked vertices](../infinite-plays-of-the-confining-game/an-infinite-confining-play-with-a-survivor-outside-the-marked-vertices.md)
- [Separation over a larger marked set, and isolating a marked vertex](../infinite-plays-of-the-confining-game/marked-vertices-and-larger-marked-sets-in-separation.md), item 1

## Remarks

The proof here does not use bounded batches of marks: in an $\aleph_1$-saturated graph Flipper marks every vertex of a countable elementary subgraph, one per move, and a vertex that survives all arenas lies outside it.

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, Theorem 1.4(4)–(5), p. 6, §3.1 on batches, p. 16, and §8, Theorem 8.1 and Claims 8.3–8.4, pp. 35–37.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, Theorem 5, (4) to (5), p. 128:5, and §3.3, Theorem 16, p. 128:12.
