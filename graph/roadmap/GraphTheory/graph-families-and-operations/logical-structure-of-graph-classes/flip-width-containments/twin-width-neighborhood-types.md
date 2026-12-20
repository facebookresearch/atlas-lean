# Neighborhood types around red balls

Let $G$ be a nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $d\ge 2$ and $r\ge 1$ be integers, and fix an [uncontraction sequence](twin-width.md) $\mathcal P_1,\ldots,\mathcal P_m$ with maximum red degree at most $d$. Fix $1<i\le m$ and $v\in V(G)$, and use the [red-ball notation](twin-width-red-ball-notation.md) $B_s^j$, $\mathcal F$, $W$, $R$ and $\mathcal R$ of this sequence. Then the [shatter function](graph-shatter-function.md) bounds the number of classes by

$$
|\mathcal R|\le\pi_G\bigl(2(d+3)d^{2r-1}\bigr).
$$

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Twin-width via red graphs](twin-width.md)
- [Red balls across one split](twin-width-red-balls-across-split.md)
- [Shatter function of a graph](graph-shatter-function.md)
- [Red balls and neighborhood classes of an uncontraction sequence](twin-width-red-ball-notation.md)

## Proof depends on

- [Red balls across one split](twin-width-red-balls-across-split.md)

## Expansion

- Prove that $|B^i_{2r-1}(\mathcal F)|\le 2(d+3)d^{2r-1}$ (Toruńczyk, 2024, arXiv:2302.00352v3, Appendix G.1).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.1, Claim G.2 and its proof.
- Toruńczyk, arXiv:2302.00352v3 (2024), read; published as the work cited above.
