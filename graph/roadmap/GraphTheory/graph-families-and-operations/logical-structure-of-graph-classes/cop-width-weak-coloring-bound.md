# Cop-width is at most the weak coloring number at twice the radius, plus one

Let $G$ be a finite simple graph and let $r\ge 1$ be an integer. If $\operatorname{copwidth}_r(G)$ is the least number of cops that win the radius-$r$ Cops and Robber game on $G$, as defined on [Bounding flip-width by cop-width](flip-width-cop-bound.md), and $\operatorname{wcol}_{2r}(G)$ is the [weak coloring number](../../graph-coloring/part-01/degeneracy-and-greedy-coloring/weak-coloring-numbers.md) at radius $2r$, then

$$
\operatorname{copwidth}_r(G)\le \operatorname{wcol}_{2r}(G)+1.
$$

In that game the cops move by helicopter and the robber sees their announced destinations. Before they land, he may stay put or run along a path of length at most $r$ that avoids the cops remaining on the ground, and the cops win by landing on his vertex.

## Proof

Fix a total order on $V(G)$ in which every vertex weakly $2r$-reaches at most $\operatorname{wcol}_{2r}(G)$ smaller vertices. When the robber stands on $v$, place the cops on $v$ and on the smaller vertices that $v$ weakly $2r$-reaches. Let $m_i$ be the least vertex of the path the robber runs in round $i$. If $m_{i+1}$ were not larger than $m_i$, the two consecutive paths, cut at $m_{i+1}$, would show that $m_{i+1}$ is weakly $2r$-reachable from the robber's position before round $i+1$. A cop would then stand on $m_{i+1}$ during that round, and the robber's path could not pass through it. So $m_1<m_2<\cdots$, and the cops win within $|V(G)|$ rounds.

## Depends on

- [Bounding flip-width by cop-width](flip-width-cop-bound.md)
- [Weak coloring numbers](../../graph-coloring/part-01/degeneracy-and-greedy-coloring/weak-coloring-numbers.md)

## Proof depends on

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, published in FOCS 2023, pp. 663–700 (as cited on main at `GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/flip-width.md`); read in arXiv:2302.00352v3. In the numbering of arXiv v3: §4, Definition 4.1 and the description of the game, p. 16; Theorem 4.5 (the upper bound) and the first paragraph of its proof, pp. 17–18.
