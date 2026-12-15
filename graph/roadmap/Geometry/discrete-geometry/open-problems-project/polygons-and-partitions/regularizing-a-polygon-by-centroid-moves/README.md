# Regularizing a polygon by centroid moves (TOPP 60)

[TOPP 60](https://topp.openproblem.net/p60) asks whether moving one vertex at a time along its line through the vertex centroid can make a polygon regular.

- [Can vertex-centroid moves make a polygon regular?](vertex-centroid-polygon-regularization.md)
- [The area centroid of a simple polygon](area-centroid-of-a-simple-polygon.md)
- [Can area-centroid moves make a simple polygon regular?](making-a-simple-polygon-regular-by-area-centroid-moves.md)

## The move rule

Use the [arithmetic centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md) of the current vertex positions. If the chosen vertex differs from this centroid, it travels along their line while every other vertex stays fixed. Recompute the vertex centroid for the next move.

In the model in [Guan's preprint, Section 1, equation (1)](https://arxiv.org/html/2607.22981v3), the same move is described using the mean $c_i$ of the other vertices: a vertex $p_i$ off that mean moves on a straight segment to $c_i+\lambda(p_i-c_i)$. The preprint calls the move positive when $\lambda>0$. If the chosen vertex equals the centroid at the start, its immobile convention permits no motion, and its permissive convention permits a departure in any direction.

The separate area-centroid variant uses the centroid of the polygon's region, not its list of vertices; both centers move as the vertex moves, but the vertex centroid stays on the line through the vertex and the centroid at the start of the move, while the area centroid in general leaves it, so the vertex chases or flees a moving target off that line. The two centers coincide for a triangle, and the area centroid also stays on that line when the moving vertex lies on a mirror axis of the polygon. [Can area-centroid moves make a simple polygon regular?](making-a-simple-polygon-regular-by-area-centroid-moves.md) states that question and its moves together.
