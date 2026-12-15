# Neighborhood types around red balls

Let $G$ be a nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $d\ge 2$ and $r\ge 1$ be integers, and fix an [uncontraction sequence](twin-width.md) $\mathcal P_1,\ldots,\mathcal P_m$ with maximum red degree at most $d$. Fix $1<i\le m$, $v\in V(G)$, and a family $\mathcal F$ given by [red balls across one split](twin-width-red-balls-across-split.md), using the red-ball notation of that result. Set

$$
W=\bigcup_{Q\in B_{2r-1}^i(\mathcal F)}Q,
\qquad
R=V(G)\setminus\bigcup_{Q\in B_{2r}^i(\mathcal F)}Q.
$$

Let $\mathcal R$ be the [partition](../../../../SetTheory/sets-functions-relations/set-partition.md) of $R$ into the nonempty equivalence classes of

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

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Twin-width via red graphs](twin-width.md)
- [Red balls across one split](twin-width-red-balls-across-split.md)
- [Shatter function of a graph](graph-shatter-function.md)

## Proof depends on

None.

## Expansion

- Define the red balls $B^j_s(x)$ and $B^j_s(\mathcal H)$ of an uncontraction sequence and the family $\mathcal F$ of [red balls across one split](twin-width-red-balls-across-split.md) (Appendix G.1).
- Prove that $|B^i_{2r-1}(\mathcal F)|\le 2(d+3)d^{2r-1}$ (Appendix G.1).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.1, Claim G.2 and its proof.
