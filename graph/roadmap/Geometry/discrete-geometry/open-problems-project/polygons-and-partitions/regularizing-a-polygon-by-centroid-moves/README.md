# Regularizing a polygon by centroid moves (TOPP 60)

[TOPP 60](https://topp.openproblem.net/p60) asks whether moving one vertex at a time along its line through the vertex centroid can make a polygon regular.

- [Can unconstrained vertex-centroid moves make a configuration regular?](vertex-centroid-regularization-unconstrained.md)
- [Can vertex-centroid moves make a polygon regular through simple polygons?](vertex-centroid-regularization-through-simple-polygons.md)
- [Can positive vertex-centroid moves make a polygon regular?](vertex-centroid-regularization-with-positive-moves.md)
- [The vertex-centroid move](vertex-centroid-move.md)
- [Can area-centroid moves make a simple polygon regular?](area-centroid-polygon-regularization.md)

## The move rule

Use the [arithmetic centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md) of the current vertex positions. If the chosen vertex differs from this centroid, it travels along their line while every other vertex stays fixed. Recompute the vertex centroid for the next move.

In the model in [Guan's preprint, Section 1, equation (1)](https://arxiv.org/html/2607.22981v3), the same move is described using the mean $c_i$ of the other vertices: a vertex $p_i$ off that mean moves on a straight segment to $c_i+\lambda(p_i-c_i)$. The preprint calls the move positive when $\lambda>0$. If the chosen vertex equals the centroid at the start, its immobile convention permits no motion, and its permissive convention permits a departure in any direction.

The separate area-centroid variant uses the centroid of the polygon's region, not its list of vertices. Guan models this variant by motion toward or away from the instantaneous area centroid rather than by a fixed straight-line slide.
