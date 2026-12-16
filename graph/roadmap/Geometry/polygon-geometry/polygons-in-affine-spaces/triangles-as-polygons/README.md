# Triangles as three-vertex polygons

Let $P$ be an affine space modelled on a left module over a ring $R$. An affine triangle in $P$ consists of an ordered triple of affinely independent points over $R$. Sending the triangle with vertices $(a,b,c)$ to the three-vertex polygon with that same ordered vertex sequence defines an injective map from affine triangles to three-vertex polygons in $P$.

## Idea

A polygon records an order on its vertices but does not require affine independence. An affine triangle carries that additional requirement. Passing to its polygon forgets the requirement, not the order.

## Statements

- [Embedding affine triangles into three-vertex polygons](polygon-of-triangle.md)
- [Affine triangle of a nondegenerate three-vertex polygon](triangle-of-polygon.md)
- [Cyclic vertex triples of an affine triangle](independence-of-cyclic-triples.md)
- [Recovering the polygon after conversion to a triangle](recover-polygon.md)
- [Recovering the triangle after conversion to a polygon](recover-triangle.md)

## In Mathlib

- [The vertex sequence of the polygon of a triangle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Polygon/Basic.lean#L113 "Affine.Triangle.toPolygon_vertices").
- [The point sequence of the triangle of a polygon](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Polygon/Basic.lean#L132 "Polygon.toTriangle_points").
