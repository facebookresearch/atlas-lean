# Size of the flipper partition

Let $G$ be a nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $d\ge 2$ and $r\ge 1$ be integers, and fix an [uncontraction sequence](twin-width.md) $\mathcal P_1,\ldots,\mathcal P_m$ with maximum red degree at most $d$. Fix $1<i\le m$ and $v\in V(G)$. Fix a family $\mathcal F$ given by [red balls across one split](twin-width-red-balls-across-split.md), with its red-ball notation, and fix the [partition](../../../../SetTheory/sets-functions-relations/set-partition.md) $\mathcal R$ of

$$
R=V(G)\setminus\bigcup_{Q\in B_{2r}^i(\mathcal F)}Q
$$

by [neighborhood types around red balls](twin-width-neighborhood-types.md). Then

$$
\mathcal P_i'=B_{2r}^i(\mathcal F)\cup\mathcal R
$$

is a partition of $V(G)$, with its size bounded in terms of the [shatter function](graph-shatter-function.md) by

$$
|\mathcal P_i'|
\le
2(d+3)d^{2r}
+\pi_G\bigl(2(d+3)d^{2r-1}\bigr).
$$

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Twin-width via red graphs](twin-width.md)
- [Red balls across one split](twin-width-red-balls-across-split.md)
- [Neighborhood types around red balls](twin-width-neighborhood-types.md)
- [Shatter function of a graph](graph-shatter-function.md)

## Proof depends on

- [Neighborhood types around red balls](twin-width-neighborhood-types.md)

## Expansion

- Define the red balls $B^j_s(x)$ and $B^j_s(\mathcal H)$ of an uncontraction sequence and the family $\mathcal F$ of [red balls across one split](twin-width-red-balls-across-split.md) (Appendix G.1).
- Define the [partition](../../../../SetTheory/sets-functions-relations/set-partition.md) $\mathcal R$ of $R$ into classes of equal neighbourhood in $W$ (Appendix G.1).
- Prove that $|B^i_{2r}(\mathcal F)|\le 2(d+3)d^{2r}$ (Appendix G.1, display after Claim G.2).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.1, definition of $\mathcal P_i'$ and the displayed bound on its size immediately following Claim G.2.
