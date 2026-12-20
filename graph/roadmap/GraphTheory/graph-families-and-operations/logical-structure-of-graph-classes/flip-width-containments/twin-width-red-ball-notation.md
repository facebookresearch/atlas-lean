# Red balls and neighborhood classes of an uncontraction sequence

Let $G$ be a nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md) and fix an [uncontraction sequence](twin-width.md) $\mathcal P_1,\ldots,\mathcal P_m$ of $G$. For integers $1\le j\le m$ and $s\ge 0$ and a vertex $x\in V(G)$, the red ball $B_s^j(x)$ is the family of parts of $\mathcal P_j$ at distance at most $s$ in the [red graph](twin-width.md) of $\mathcal P_j$ from the part containing $x$. For a family $\mathcal H\subseteq\mathcal P_j$, the red ball $B_s^j(\mathcal H)$ is the family of parts of $\mathcal P_j$ at red-graph distance at most $s$ from some member of $\mathcal H$.

For $1<i\le m$ and $v\in V(G)$, let $A,B\in\mathcal P_i$ be the two parts with $A\cup B\in\mathcal P_{i-1}$. The family $\mathcal F\subseteq\mathcal P_i$ of parts for this split consists of the part containing $v$, the parts $A$ and $B$, and every other part $C$ for which there are both an edge and a nonedge of $G$ between $C$ and $A\cup B$.

For an integer $r\ge 1$, set

$$
W=\bigcup_{Q\in B_{2r-1}^i(\mathcal F)}Q,
\qquad
R=V(G)\setminus\bigcup_{Q\in B_{2r}^i(\mathcal F)}Q,
$$

and let $\mathcal R$ be the [partition](../../../../SetTheory/sets-functions-relations/set-partition.md) of $R$ into the nonempty equivalence classes of the relation $x\sim y$ if and only if $N_G(x)\cap W=N_G(y)\cap W$, where $N_G(x)$ is the set of vertices adjacent to $x$.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Twin-width via red graphs](twin-width.md)
- [Partition of a set](../../../../SetTheory/sets-functions-relations/set-partition.md)

## Proof depends on

None.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.1, proof of Theorem 7.1: the balls $B_r^i(v)$ and $B_r^i(\mathcal F)$, the family $\mathcal F$ in the proof of Claim G.1, and the set $R$ with its partition $\mathcal R$ before Claim G.2.
