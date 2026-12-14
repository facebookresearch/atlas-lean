# Neighborhood types around red balls

Let $G$ be a nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $d\ge 2$ and $r\ge 1$ be integers, and fix an [uncontraction sequence](twin-width.md) $\mathcal P_1,\ldots,\mathcal P_m$ with maximum red degree at most $d$. Fix $1<i\le m$, $v\in V(G)$, and a family $\mathcal F$ given by [red balls across one split](twin-width-red-balls-across-split.md), using the red-ball notation of that result. Set

$$
W=\bigcup_{Q\in B_{2r-1}^i(\mathcal F)}Q,
\qquad
R=V(G)\setminus\bigcup_{Q\in B_{2r}^i(\mathcal F)}Q.
$$

Let $\mathcal R$ be the partition of $R$ into the nonempty equivalence classes of

$$
x\sim y
\quad\Longleftrightarrow\quad
N_G(x)\cap W=N_G(y)\cap W,
\qquad x,y\in R,
$$

where $N_G(x)$ is the set of vertices adjacent to $x$. Then the [shatter function](graph-shatter-function.md) bounds the number of classes by

$$
|\mathcal R|\le\pi_G\bigl(2(d+3)d^{2r-1}\bigr).
$$

Every $P\in\mathcal R$ is homogeneous toward every $Q\in B_{2r-1}^i(\mathcal F)$: all pairs in $P\times Q$ are edges of $G$, or all are nonedges.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Twin-width via red graphs](twin-width.md)
- [Red balls across one split](twin-width-red-balls-across-split.md)
- [Shatter function of a graph](graph-shatter-function.md)

## Proof depends on

- Appendix G.1, the red-ball cardinality estimate and the choice of one representative from each part.
- Appendix G.1, homogeneity between a part outside the radius-$2r$ red ball and a part inside the radius-$(2r-1)$ red ball.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.1, Claim G.2 and its proof.
