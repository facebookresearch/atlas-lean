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

## Expansion

- Prove that, for a $\mathcal P$-flip $G'$ of $G$ and vertices $u,v$ in one part of $\mathcal P$, $(N_G(u)\triangle N_G(v))\setminus\{u,v\}=(N_{G'}(u)\triangle N_{G'}(v))\setminus\{u,v\}$ (used without proof in Toruńczyk, 2024, arXiv:2302.00352v3, §5.4, proof of Lemma 5.20).
- Prove that when $b=0$ any single vertex of $G$ forms a set of $b+1=1$ mutual $0$-near-twins (not covered in Toruńczyk, 2024, arXiv:2302.00352v3, §5.4, proof of Lemma 5.20).
- Prove that $\mathrm{fw}_1(G)\ge 1$ for every graph $G$ with at least one vertex (not covered in Toruńczyk, 2024, arXiv:2302.00352v3, §5.4, proof of Lemma 5.20).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, §5.4, Lemma 5.20 and its proof.
- Toruńczyk, arXiv:2302.00352v3 (2024), read; published as the work cited above.
