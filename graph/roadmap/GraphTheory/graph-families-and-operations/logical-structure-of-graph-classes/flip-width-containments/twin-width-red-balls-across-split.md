# Red balls across one split

Let $G$ be a nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md), let $d\ge 0$ and $r\ge 0$ be integers, and fix an [uncontraction sequence](twin-width.md) $\mathcal P_1,\ldots,\mathcal P_m$ of $G$ whose [red graphs](twin-width.md) have maximum degree at most $d$. For a vertex $x\in V(G)$, let $B_s^j(x)$ be the family of parts at red-graph distance at most $s$ from its containing part in $\mathcal P_j$. For a family $\mathcal H\subseteq\mathcal P_j$, let $B_s^j(\mathcal H)$ be the family of parts at red-graph distance at most $s$ from some member of $\mathcal H$, where $s\ge 0$ is an integer.

Fix $1<i\le m$ and $v\in V(G)$. Let $A,B\in\mathcal P_i$ be the two children of the part $S=A\cup B\in\mathcal P_{i-1}$. Let $\mathcal F\subseteq\mathcal P_i$ consist of the part containing $v$, the parts $A,B$, and every other part $C$ for which there are both an edge and a nonedge of $G$ between $C$ and $S$. Then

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

## Proof depends on

- Appendix G.1, the construction of the family from the two split children, the part containing the chosen vertex, and the old split part's red neighbors.

## Expansion

1. Prove that $|\mathcal F|\le d+3$ and that $\bigcup B_r^{i-1}(v)\subseteq\bigcup B_r^i(\mathcal F)$.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.1, Claim G.1 and its proof.
