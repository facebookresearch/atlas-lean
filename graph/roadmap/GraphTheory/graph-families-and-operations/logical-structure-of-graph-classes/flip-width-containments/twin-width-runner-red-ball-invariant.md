# Preservation of the runner's red-ball invariant

Let $G$ be a nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $d\ge 2$ and $r\ge 1$ be integers, and fix an [uncontraction sequence](twin-width.md) $\mathcal P_1,\ldots,\mathcal P_m$ with maximum red degree at most $d$. Use the [red-ball notation](twin-width-red-ball-notation.md) $B_s^j$, $\mathcal F$, $W$, $R$ and $\mathcal R$ of this sequence.

Fix $1<i\le m$. In the [radius-$r$ flipper game](../flip-width.md), let $c_{i-1}$ be the runner's preceding position and $G_{i-1}$ the preceding announced graph. Write $B_s^H(x)$ for the vertices at graph distance at most $s$ from $x$ in a graph $H$. Assume

$$
B_r^{G_{i-1}}(c_{i-1})
\subseteq
\bigcup_{P\in B_r^{i-1}(c_{i-1})}P.
$$

Take $\mathcal F$, $W$, $R$ and $\mathcal R$ for $v=c_{i-1}$, and let $\mathcal P_i'=B_{2r}^i(\mathcal F)\cup\mathcal R$, a [partition](../../../../SetTheory/sets-functions-relations/set-partition.md) of $V(G)$. Let $G_i$ be the [partition flip](../flip-width-partition-flips.md) of the original graph $G$ along $\mathcal P_i'$ that flips exactly those pairs of distinct parts which are complete in $G$.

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
- [Red balls and neighborhood classes of an uncontraction sequence](twin-width-red-ball-notation.md)
- [Partition of a set](../../../../SetTheory/sets-functions-relations/set-partition.md)

## Proof depends on

- [Red balls across one split](twin-width-red-balls-across-split.md)
- [Neighborhood types around red balls](twin-width-neighborhood-types.md)

## Expansion

- Prove that every $P\in\mathcal R$ is homogeneous toward every $Q\in B^i_{2r-1}(\mathcal F)$: all pairs in $P\times Q$ are edges of $G$, or all are nonedges (stated without proof in Toruńczyk, 2024, arXiv:2302.00352v3, Appendix G.1, Claim G.2).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.1, Claim G.3 and the singleton-partition conclusion of the proof; §5, flipper-game timing.
- Toruńczyk, arXiv:2302.00352v3 (2024), read; published as the work cited above.
