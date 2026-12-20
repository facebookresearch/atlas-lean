# Red balls across one split

Let $G$ be a nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $d\ge 0$ and $r\ge 0$ be integers, and fix an [uncontraction sequence](twin-width.md) $\mathcal P_1,\ldots,\mathcal P_m$ of $G$ whose [red graphs](twin-width.md) have maximum degree at most $d$. Use the [red-ball notation](twin-width-red-ball-notation.md) $B_s^j$ and $\mathcal F$ of this sequence.

Fix $1<i\le m$ and $v\in V(G)$. Then

$$
|\mathcal F|\le d+3
\quad\text{and}\quad
\bigcup_{P\in B_r^{i-1}(v)}P
\subseteq
\bigcup_{Q\in B_r^i(\mathcal F)}Q.
$$

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Twin-width via red graphs](twin-width.md)
- [Red balls and neighborhood classes of an uncontraction sequence](twin-width-red-ball-notation.md)

## Proof depends on

None.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.1, Claim G.1 and its proof.
