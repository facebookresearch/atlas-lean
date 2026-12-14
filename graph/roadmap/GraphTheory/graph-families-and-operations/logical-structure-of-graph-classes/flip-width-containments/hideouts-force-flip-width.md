# Hideouts force a flip-width lower bound

Let $G$ be a [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $k,d\ge 1$ be integers, and let $r\in\mathbb N\cup\lbrace\infty\rbrace$, where $\mathbb N$ includes zero. If $G$ has an [$(r,k,d)$-hideout](hideouts.md), then its [radius-$r$ flip-width](../flip-width.md) satisfies

$$
\mathrm{fw}_r(G)>k.
$$

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Hideouts](hideouts.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Hideouts](hideouts.md)
- [Flip-width](../flip-width.md)
- The initial runner position, the runner's ball invariant in the previous flip, and avoidance of the exceptional vertices in the next flip (§5.2, proof of Lemma 5.5).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, §5.2, Lemma 5.5 and its proof.
