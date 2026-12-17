# Realization and Euler cost of balanced polygon weights

For a word list $w_1,\ldots,w_r$ as in the definition of inverse-letter polygon types, let $\mathcal P$ be its finite set of polygon types. Write $k(P)$ for the length of $P$ and $\bar\alpha=(y,x)$ for the reverse of an arc $\alpha=(x,y)$. The allowed real weight vectors $p=(p_P)_{P\in\mathcal P}$ form a rational polyhedral cone given by $p_P\ge 0$ and the equations

$$
\sum_{P:\,\alpha\in P}p_P=\sum_{P:\,\bar\alpha\in P}p_P\qquad\text{for each arc }\alpha.
$$

Every integral vector in this cone is realized as follows. Take $p_P$ oriented disks of each type $P$ and mark $k(P)$ pairwise disjoint closed intervals on the boundary of each disk, labeled by the arcs of $P$ in cyclic order along the induced boundary orientation. Match intervals labeled $\alpha$ with intervals labeled $\bar\alpha$, using every marked interval exactly once. For each matched pair, attach opposite sides of an oriented rectangle to the two intervals by homeomorphisms that reverse the induced boundary orientations. Every resulting surface $S$ is compact and oriented, has no closed components, has nonpositive Euler characteristic on each component, and has Euler cost

$$
-\chi(S)=\frac12\sum_{P\in\mathcal P}\bigl(k(P)-2\bigr)p_P.
$$

Let $X$ be the graph with one vertex and one oriented loop edge for each element of the chosen free basis. For $1\le j\le r$, let $\gamma_j:S_j^1\to X$ read $w_j$ in the positive direction on its oriented parameter circle, and let $\gamma$ be the union of these maps. The surface admits maps $f:S\to X$ and $b:\partial S\to\bigsqcup_{j=1}^r S_j^1$ with $f|_{\partial S}=\gamma\circ b$, such that each boundary component maps by $b$ as an orientation-preserving covering of one parameter circle. For any occurrence $x$ in $w_j$, let $m_P(x)$ count the arcs of $P$ whose first occurrence is $x$. The sum of the degrees of the boundary components covering $S_j^1$ is

$$
\sum_{P\in\mathcal P}m_P(x)p_P.
$$

This count is independent of the position $x$ chosen in $w_j$: each rectangle contributes one boundary side for each of its two paired occurrences, and each circuit around $S_j^1$ reads every position in $w_j$ once. The zero vector is realized by the empty surface.

## Depends on

- [Free group](../../../free-groups/free-group.md)
- [Inverse-letter polygon types for cyclic words](inverse-letter-polygon-types.md)

## Proof depends on

None.

## Sources

- Danny Calegari, Stable commutator length is rational in free groups, J. Amer. Math. Soc. 22 (2009), 941–961, doi:10.1090/S0894-0347-09-00634-1; arXiv:0802.1352v3, Section 3.3, integral weight realization, property (4) of the constructed branched surface, Euler characteristic calculation, and boundary-degree map; Section 4, rectangle and polygon correspondence, gluing equations, and objective after Definition 4.1.
