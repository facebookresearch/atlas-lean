# Can area-centroid moves make a simple polygon regular?

[TOPP 60](https://topp.openproblem.net/p60) asks whether a polygon can be made regular by moves that each slide one vertex along the line through it and the centroid of the vertices, and proposes a harder variant that uses the area centroid instead: "A more difficult variant would be to use the area centroid rather than the vertex centroid, in which case $m(t)$ does not remain on $L$, so that a vertex move would have the flavor of pursuit of a moving target." [There $m(t)$ is the moving centroid and $L$ the line through the moving vertex and the centroid at the start of the move.]

In that variant, let $n\ge 3$ and let $P=(p_1,\ldots,p_n)$ be a [simple polygon](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md) in the plane. An **area-centroid move** moves one vertex over a finite time while the other vertices stay fixed, the moving vertex pursuing, or retreating from, the [area centroid](area-centroid-of-a-simple-polygon.md) $g(P)$ of the region enclosed by the current polygon, which moves as the vertex moves, and every configuration along the move is a simple polygon. The source poses the variant without fixing the law of that pursuit, so the question below is asked of the moves it describes; the preprint quoted in the Remarks formalizes them as a flow, which this page does not assume.

**Question.** Can every simple polygon be carried by a finite sequence of area-centroid moves, with every polygon along every move simple, to a nondegenerate regular $n$-gon whose vertices are $p_1,\ldots,p_n$ consecutive around its boundary, of either orientation: a target $p_k=c+r\,R_{\pm\theta}^{\,k}u$ with $\theta=2\pi/n$, a center $c$, a radius $r>0$, a unit vector $u$ and $R_\alpha$ the rotation by $\alpha$?

## Depends on

- [Simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md), for the starting and intermediate polygons.
- [The area centroid of a simple polygon](area-centroid-of-a-simple-polygon.md)

## Proof depends on

The question does not assume an answer.

## Remarks

Claims of an unrefereed preprint, neither assumed above nor settled: Guan, arXiv:2607.22981v3 (October 23, 2026). Section 1, Model, formalizes a move of the variant as a flow segment of

$$
\dot{p}_{i}=p_{i}-g(P),\qquad\dot{p}_{j}=0\quad(j\neq i),
$$

"run forward (outward) or backward (inward). Because $g(P)$ moves with $p_{i}$, the path of the vertex can curve (Figure 1)", and adds: "An execution is a finite sequence of moves; flow segments run over compact subintervals of their existence intervals, and identity moves are not counted. An execution stays in a set if every intermediate configuration does." On that reading of the moves the preprint claims an answer. Section 1: "For both centroids, orientation is the only obstruction to exact control between simple polygons and to shape control under one-sided motion." Theorem 1 (Exact polygon control): "Let $P$ and $Q$ be simple labeled $n$-gons. For the vertex-centroid system and for the area-centroid system, the following are equivalent: (i) $P$ and $Q$ have the same orientation. (ii) A finite execution through simple polygons takes $P$ exactly to $Q$; vertex-centroid moves are positive, and area-centroid flows may run in either direction. (iii) For each direction, inward or outward, a finite execution through simple polygons using only moves in that direction takes $P$ to $aQ+b\mathbf{1}^{\mathsf{T}}$ for some $a>0$ and $b\in\mathbb{R}^{2}$."

## Sources

- E. D. Demaine, J. S. B. Mitchell and J. O'Rourke (eds.), [*The Open Problems Project*, Problem 60: Transforming Polygons via Vertex-Centroid Moves](https://topp.openproblem.net/p60) (entry revised 15 August 2005; read 14 December 2026), for the regularization question and for the area-centroid variant, quoted above.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Model and Figure 1, and Theorem 1, for the claims quoted in the Remarks. The source is an unrefereed preprint.
