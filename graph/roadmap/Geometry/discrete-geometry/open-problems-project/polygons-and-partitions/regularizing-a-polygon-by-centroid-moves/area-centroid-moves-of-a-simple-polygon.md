# Area-centroid moves of a simple polygon

Let $n\ge 3$ and let $P=(p_1,\ldots,p_n)$ be a [simple polygon](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-simple-polygon.md) in the plane, with [area centroid](area-centroid-of-a-simple-polygon.md) $g(P)$.

For an index $i$, the **area-centroid field** at $i$ moves the vertex $p_i$ away from the area centroid at unit relative rate and holds the other vertices fixed:

$$
\dot p_i=p_i-g(P),\qquad \dot p_j=0\quad(j\neq i).
$$

An **area-centroid move** at $i$ is a solution $t\mapsto P(t)$ of that system on a compact interval $[a,b]$ along which every configuration is a simple polygon, so that $g(P(t))$ is defined throughout, taken in one of its two time directions: an **outward** move runs the flow forward, starting at $P(a)$ and ending at $P(b)$, and an **inward** move runs it backward, starting at $P(b)$ and ending at $P(a)$. The area centroid is evaluated at the current polygon at every time, and it moves as $p_i$ moves, so in general the path of $p_i$ is a curve, not a segment of the line through $p_i$ and the area centroid fixed at the start of the move. The other vertices are where they were.

An **execution** is a finite sequence of area-centroid moves, the first starting at a given polygon and each later one starting where the previous one ended; the index may differ from move to move, and an index may be used more than once. A move whose solution is constant, which happens exactly when the active vertex sits at the area centroid, changes nothing and is not counted. An execution **stays** in a class of polygons when every configuration along every one of its moves belongs to that class.

## Depends on

- [Simple polygon boundary](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-simple-polygon.md)
- [The area centroid of a simple polygon](area-centroid-of-a-simple-polygon.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Guan, arXiv:2607.22981v3 (October 23, 2026), Section 1, Model: "An area-centroid move is a flow segment of

$$
\dot{p}_{i}=p_{i}-g(P),\qquad\dot{p}_{j}=0\quad(j\neq i),
$$

run forward (outward) or backward (inward). Because $g(P)$ moves with $p_{i}$, the path of the vertex can curve (Figure 1)." The same paragraph adds: "An execution is a finite sequence of moves; flow segments run over compact subintervals of their existence intervals, and identity moves are not counted. An execution stays in a set if every intermediate configuration does." The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60): "A more difficult variant would be to use the area centroid rather than the vertex centroid, in which case $m(t)$ does not remain on $L$, so that a vertex move would have the flavor of pursuit of a moving target."
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Model and Figure 1, for the flow, the direction of a move, the curvature of the path and the notion of an execution.
