# Every right-angled Artin group embeds in a pure braid group

**Theorem (after Kim and Koberda).** Let $\Lambda$ be a finite simple graph and let $A(\Lambda)$ be its right-angled Artin group, the [Artin group](../artin-groups/artin-group.md) of the Coxeter matrix with entry $2$ for every pair of adjacent vertices and entry $\infty$ for every other pair of distinct vertices. Then $A(\Lambda)$ embeds in the [pure braid group](pure-braid-group.md) $P_n$ for some $n$, and then in the [braid group](../endomorphisms-of-braid-groups/braid-group.md) $B_m$ for every $m \ge n$.

## Depends on

- [Artin group](../artin-groups/artin-group.md)
- [Pure braid group](pure-braid-group.md)
- [Braid group on n strands](../endomorphisms-of-braid-groups/braid-group.md)

## Proof depends on

- [Every right-angled Artin group embeds in the right-angled Artin group of an anti-tree](../artin-groups/every-raag-embeds-in-an-anti-tree-raag.md)
- [The right-angled Artin group of the complement of a planar graph embeds in a pure braid group](planar-complement-raag-embeds-in-a-pure-braid-group.md)
- [Each pure braid group is a split extension of the next smaller one by a free group](pure-braid-groups-split-over-free-groups.md)
- [A function on a nonempty set has a left inverse if and only if it is injective](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/one-sided-inverses.md)

## Expansion

A good expansion adds a page showing that every finite tree is planar, the step by which the source applies Lemma 13 to the trees that Theorem 1 provides (proof of Corollary 2 (1), p. 9; trees are planar, p. 4).

## Remarks

The source's claims beyond the statement above. Quasi-isometric group embeddings into $P_n$ for word metrics exist as well (Kim and Koberda, Corollary 2 (1), p. 2), and when $\Lambda$ has $k \ge 2$ vertices one can take $n = 2^{2^{k^2}}$ (Kim and Koberda, pp. 9–10).

## Sources

- S.-H. Kim and T. Koberda, *Anti-trees and right-angled Artin subgroups of braid groups*, Geometry & Topology 19(6) (2015), 3289–3306, doi:10.2140/gt.2015.19.3289 (not read; unverified), read as arXiv:1312.6465v4, <https://arxiv.org/abs/1312.6465v4>: Corollary 2 (1), p. 2, with its proof from Theorem 1 and Lemma 13, p. 9. Lemma 13 is credited there to its reference [18]: J. Crisp and B. Wiest, *Quasi-isometrically embedded subgroups of braid and diffeomorphism groups*, Trans. Amer. Math. Soc. 359(11) (2007), 5485–5503 (not read; unverified). The source writes $G(\Gamma)$ for the right-angled Artin group in which two generators commute exactly when their vertices are not adjacent, so its statements about $G(\Gamma)$ concern $A(\Gamma^c)$. It states the embeddings in $P_n$ as quasi-isometric group embeddings; the page states the injectivity. Kim and Koberda supply the embedding into $P_n$ (Corollary 2 (1), p. 2; proof p. 9); the embedding into $B_m$ for every $m \ge n$ is derived here.
- J. González-Meneses, *Basic results on braid groups*, Annales Mathématiques Blaise Pascal 18(1) (2011), 15–59, doi:10.5802/ambp.293 (not read; unverified), read as arXiv:1010.0321v1, <https://arxiv.org/abs/1010.0321v1>: §2, the exact sequence (2.2) of pure braid groups and its splitting, pp. 12–13, and the group section of the map that deletes the last strand, which adds a strand, p. 13.
