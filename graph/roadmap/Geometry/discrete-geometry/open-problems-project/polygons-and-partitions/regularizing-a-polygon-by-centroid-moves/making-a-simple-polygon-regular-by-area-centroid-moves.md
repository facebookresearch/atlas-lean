# Can area-centroid moves make a simple polygon regular?

[TOPP 60](https://topp.openproblem.net/p60) asks whether a polygon can be made regular by moves that each slide one vertex along the line through it and the centroid of the vertices, and proposes a harder variant that uses the area centroid instead: "A more difficult variant would be to use the area centroid rather than the vertex centroid, in which case $m(t)$ does not remain on $L$, so that a vertex move would have the flavor of pursuit of a moving target." [There $m(t)$ is the moving centroid and $L$ the line through the moving vertex and the centroid at the start of the move.]

Let $n\ge 3$, let $P=(p_1,\ldots,p_n)$ be a [simple polygon](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md) in the plane, and write $g(P)$ for the [area centroid](area-centroid-of-a-simple-polygon.md) of the region it encloses. In the model Guan gives for this variant, an **area-centroid move** at an index $i$ holds every other vertex fixed and follows a segment of the flow

$$\dot p_i = p_i - g(P),\qquad \dot p_j = 0 \quad (j \neq i),$$

over a compact time interval, run forward, so that the velocity of $p_i$ points away from the current centroid, or backward, so that it points toward it, and along which every configuration is a simple polygon. Only the direction of the velocity is fixed: because the centroid moves with $p_i$, the distance from $p_i$ to it need not increase along a forward move. The area centroid is evaluated at the current polygon throughout the segment, and it moves as $p_i$ moves, so in general the path of $p_i$ is a curve, not a segment of the line through $p_i$ and the centroid fixed at the start. An **execution** is a finite sequence of such moves, the first starting at a given polygon and each later one starting where the previous one ended.

**Question.** Can every simple polygon $P$ be carried by an execution of area-centroid moves to a nondegenerate regular $n$-gon $Q=(q_1,\ldots,q_n)$ of either orientation, that is, with $q_k=c+r\,R_{\pm\theta}^{\,k}u$ for $\theta=2\pi/n$, a center $c$, a radius $r>0$, a unit vector $u$ and $R_\alpha$ the rotation by $\alpha$, the execution carrying each $p_k$ to $q_k$?

## Depends on

- [Simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md), for the starting and intermediate polygons.
- [The area centroid of a simple polygon](area-centroid-of-a-simple-polygon.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. Guan, arXiv:2607.22981v3 (October 23, 2026), Section 1: "For both centroids, orientation is the only obstruction to exact control between simple polygons and to shape control under one-sided motion." Theorem 1 (Exact polygon control): "Let $P$ and $Q$ be simple labeled $n$-gons. For the vertex-centroid system and for the area-centroid system, the following are equivalent: (i) $P$ and $Q$ have the same orientation. (ii) A finite execution through simple polygons takes $P$ exactly to $Q$; vertex-centroid moves are positive, and area-centroid flows may run in either direction. (iii) For each direction, inward or outward, a finite execution through simple polygons using only moves in that direction takes $P$ to $aQ+b\mathbf{1}^{\mathsf{T}}$ for some $a>0$ and $b\in\mathbb{R}^{2}$." The source is an unrefereed preprint.

## Sources

- E. D. Demaine, J. S. B. Mitchell and J. O'Rourke (eds.), [*The Open Problems Project*, Problem 60: Transforming Polygons via Vertex-Centroid Moves](https://topp.openproblem.net/p60) (entry revised 15 August 2005; read 14 December 2026), for the regularization question and for the area-centroid variant, quoted above.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Model and Figure 1, for the flow, the direction of a move, the curvature of the path and the notion of an execution, and Section 1 and Theorem 1 for the claims quoted in the Remarks. The source is an unrefereed preprint; the question does not assume its answer.
