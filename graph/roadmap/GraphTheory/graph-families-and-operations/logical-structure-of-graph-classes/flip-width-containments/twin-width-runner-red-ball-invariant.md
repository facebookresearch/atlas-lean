# Preservation of the runner's red-ball invariant

Let $G$ be a nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $d\ge 2$ and $r\ge 1$ be integers, and fix an [uncontraction sequence](twin-width.md) $\mathcal P_1,\ldots,\mathcal P_m$ with maximum red degree at most $d$. Use the [red-ball notation](twin-width-red-balls-across-split.md) for these [partitions](../../../../SetTheory/sets-functions-relations/set-partition.md).

Fix $1<i\le m$. In the [radius-$r$ flipper game](../flip-width.md), let $c_{i-1}$ be the runner's preceding position and $G_{i-1}$ the preceding announced graph. Write $B_s^H(x)$ for the vertices at graph distance at most $s$ from $x$ in a graph $H$. Assume

$$
B_r^{G_{i-1}}(c_{i-1})
\subseteq
\bigcup_{P\in B_r^{i-1}(c_{i-1})}P.
$$

Fix a family $\mathcal F$ given by [red balls across one split](twin-width-red-balls-across-split.md) with $v=c_{i-1}$, and fix the [partition](../../../../SetTheory/sets-functions-relations/set-partition.md) $\mathcal P_i'$ given by [size of the flipper partition](twin-width-flipper-partition-size.md). Let $G_i$ be the [partition flip](../flip-width-partition-flips.md) of the original graph $G$ along $\mathcal P_i'$ that flips exactly those pairs of distinct parts which are complete in $G$.

For every runner position $c_i\in B_r^{G_{i-1}}(c_{i-1})$, the newly announced graph satisfies

$$
B_r^{G_i}(c_i)
\subseteq
\bigcup_{P\in B_r^i(c_i)}P.
$$

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Twin-width via red graphs](twin-width.md)
- [Red balls across one split](twin-width-red-balls-across-split.md)
- [Size of the flipper partition](twin-width-flipper-partition-size.md)
- [Flip-width](../flip-width.md)
- [Partition flips of a graph](../flip-width-partition-flips.md)

## Proof depends on

- [Red balls across one split](twin-width-red-balls-across-split.md)
- [Neighborhood types around red balls](twin-width-neighborhood-types.md)

## Expansion

- Define the red balls $B^j_s(x)$ and $B^j_s(\mathcal H)$ of an uncontraction sequence and the family $\mathcal F$ of [red balls across one split](twin-width-red-balls-across-split.md) (Appendix G.1).
- Define the [partition](../../../../SetTheory/sets-functions-relations/set-partition.md) $\mathcal R$ of $R$ into classes of equal neighbourhood in $W$ (Appendix G.1).
- Prove that every $P\in\mathcal R$ is homogeneous toward every $Q\in B^i_{2r-1}(\mathcal F)$: all pairs in $P\times Q$ are edges of $G$, or all are nonedges (Appendix G.1).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.1, Claim G.3 and the singleton-partition conclusion of the proof; §5, flipper-game timing.
