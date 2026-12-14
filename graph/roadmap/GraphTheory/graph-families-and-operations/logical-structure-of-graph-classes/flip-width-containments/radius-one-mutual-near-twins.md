# Mutual near-twins from radius-one flip-width

Let $G$ be a [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md) and let $b,k\in\mathbb N$, where $\mathbb N$ includes zero. If its [radius-one flip-width](../flip-width.md) satisfies $\mathrm{fw}_1(G)\le k$ and $|V(G)|>bk$, then $G$ contains a set of at least $b+1$ vertices that are [mutual $2bk$-near-twins](near-twins.md).

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Near-twins](near-twins.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Near-twins](near-twins.md)
- [Partition flips of a graph](../flip-width-partition-flips.md)
- [Hideouts](hideouts.md)
- [Hideouts force a flip-width lower bound](hideouts-force-flip-width.md)
- The low-degree set in a flip and the pigeonhole step within its partition (§5.4, proof of Lemma 5.20).

## Expansion

1. Prove the same-part invariance of the near-twin threshold under partition flips used in the proof.
2. Treat the case $b=0$, where the invoked $(1,k,bk)$-hideout has a zero parameter while hideout parameters are positive.
3. Treat the case $k=0$ as vacuous, since the flipper game's width is a positive integer.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, §5.4, Lemma 5.20 and its proof.
