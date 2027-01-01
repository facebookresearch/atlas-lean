# Cop-width at a radius

Let $G$ be a simple graph on a finite vertex set $V$, let the radius $r$ be a natural number or $\infty$, and let $k$ be a natural number, the number of cops; $k = 0$ is allowed. A position is a pair $(A, v)$: the finite set $A \subseteq V$ of vertices the cops occupied in the previous round, and the robber's vertex $v$. The cops start off the graph, so play begins at a position $(\emptyset, v)$, where the robber picks $v$. Both players see the whole position, so the cops always know where the robber is. The winning cop positions form the least set of positions closed under the following rule. A position $(A, v)$ is winning if the cops can choose a set $B \subseteq V$ of at most $k$ vertices with this property: for every path of $G$ that starts at $v$, has length at most $r$ (any length when $r = \infty$) and has no vertex in $A \cap B$, both ends included, the path's last vertex $w$ lies in $B$, where the robber is caught, or $(B, w)$ is a winning position. Thus the cops on $A \cap B$ stay on the ground during the round and block the robber's run, while the other cops fly to the rest of $B$.

The radius-$r$ cop-width $\operatorname{copwidth}_r(G)$ is the least natural number $k$, possibly $0$, for which $(\emptyset, v)$ is a winning position for every vertex $v$ of $G$; in particular it is $0$ for the graph with no vertex.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045. Version read: arXiv:2302.00352v3, §4, the description of the game before Definition 4.1, and Definition 4.1, p. 16. <https://arxiv.org/abs/2302.00352v3>
