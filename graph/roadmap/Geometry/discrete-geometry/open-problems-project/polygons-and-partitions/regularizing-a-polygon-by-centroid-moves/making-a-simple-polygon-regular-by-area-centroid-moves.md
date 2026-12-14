# Can area-centroid moves make a simple polygon regular?

In the area-centroid variant of TOPP 60, start with a simple labeled planar $n$-gon $P=(p_1,\ldots,p_n)$, with $n\ge 3$, and move it by [area-centroid moves](area-centroid-moves-of-a-simple-polygon.md): each move follows a finite segment of the flow that drives one vertex away from or toward the [area centroid](area-centroid-of-a-simple-polygon.md) of the region the current polygon encloses, holding the other vertices fixed.

Can every such polygon be carried by a finite execution of area-centroid moves, with every polygon along every move simple, to a nondegenerate regular $n$-gon whose vertices are $p_1,\ldots,p_n$ consecutive around its boundary, of either orientation: a target $p_k=c+r\,R_{\pm\theta}^{\,k}u$ with $\theta=2\pi/n$, a center $c$, a radius $r>0$, a unit vector $u$ and $R_\alpha$ the rotation by $\alpha$?

## Depends on

- [Simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md), for the starting and intermediate polygons.
- [The area centroid of a simple polygon](area-centroid-of-a-simple-polygon.md)
- [Area-centroid moves of a simple polygon](area-centroid-moves-of-a-simple-polygon.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. Guan, arXiv:2607.22981v3 (October 23, 2026), Section 1: "For both centroids, orientation is the only obstruction to exact control between simple polygons and to shape control under one-sided motion." Theorem 1 (Exact polygon control): "Let $P$ and $Q$ be simple labeled $n$-gons. For the vertex-centroid system and for the area-centroid system, the following are equivalent: (i) $P$ and $Q$ have the same orientation. (ii) A finite execution through simple polygons takes $P$ exactly to $Q$; vertex-centroid moves are positive, and area-centroid flows may run in either direction. (iii) For each direction, inward or outward, a finite execution through simple polygons using only moves in that direction takes $P$ to $aQ+b\mathbf{1}^{\mathsf{T}}$ for some $a>0$ and $b\in\mathbb{R}^{2}$." The source is an unrefereed preprint.

## Sources

- E. D. Demaine, J. S. B. Mitchell and J. O'Rourke (eds.), [*The Open Problems Project*, Problem 60: Transforming Polygons via Vertex-Centroid Moves](https://topp.openproblem.net/p60) (entry revised 15 August 2005; read 14 December 2026), for the regularization question and for the area-centroid variant: "A more difficult variant would be to use the area centroid rather than the vertex centroid, in which case $m(t)$ does not remain on $L$, so that a vertex move would have the flavor of pursuit of a moving target." [There $m(t)$ is the moving centroid and $L$ the line through the moving vertex and the centroid at the start of the move.]
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, for the model of the variant and for the target: "The target is a nondegenerate regular $n$-gon with $p_{1},\ldots,p_{n}$ in cyclic order."
