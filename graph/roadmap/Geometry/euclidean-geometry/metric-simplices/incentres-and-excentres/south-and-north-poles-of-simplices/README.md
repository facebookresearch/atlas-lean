# South and north poles of simplices

Let $A_0,\ldots,A_n$ be the affinely independent vertices of an $n$-simplex, $n\ge 1$, in an affine space whose metric comes from a real inner product on its translation space. Choose a vertex $A_i$ and let $I$ be the incentre. The south pole at $A_i$ is the second intersection of the line $A_i I$ with the circumsphere, the sphere through the vertices with centre in their affine span. A second intersection is counted at the starting point itself if there is no distinct intersection.

## Idea

The vertex gives a known point on the circumsphere. The incentre tells us which line to follow from that point when looking for the south pole.

Source: Mathlib, [the south pole construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/SouthPole.lean#L80 "Affine.Simplex.southPole").

## Statements

- [The south pole at a simplex vertex](south-pole-at-a-vertex.md)
- [The circumsphere pole determined by a choice of excentre](pole-from-an-excentre.md)
- [The opposite excentre gives the same south pole](opposite-excentre-gives-south-pole.md)
- [The north pole at a triangle vertex](north-pole-at-a-triangle-vertex.md)
- [Either non-opposite excentre gives the north pole](either-excentre-gives-north-pole.md)

## Background

- [Inscribed and escribed spheres of simplices](../inscribed-and-escribed-spheres-of-simplices/README.md)

## In Mathlib

- [South pole lemma for triangles: distance to either other vertex equals distance to the incentre](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Incenter.lean#L559 "Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter")
- [South pole lemma for triangles: distance to either other vertex equals distance to the opposite excentre](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Incenter.lean#L566 "Affine.Triangle.dist_southPole_point_eq_dist_southPole_excenter")
