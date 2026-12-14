# Inscribed and escribed spheres of simplices

Let $A_0,\ldots,A_n$ be the affinely independent vertices of an $n$-simplex, $n\ge 1$, in an affine space whose metric comes from a real inner product on its translation space. Write $h_i$ for the distance from $A_i$ to the affine span of the other vertices. For a subset $J$ of the vertex indices, put $u_i=-1/h_i$ if $i\in J$ and $u_i=1/h_i$ otherwise. Write $H=\sum_{i=0}^n u_i$.

When $H\ne 0$, the sphere for $J$ has as its centre the point with barycentric coordinates $u_i/H$ and as its radius $1/|H|$. The insphere is the choice $J=\varnothing$. When $H=0$, the construction returns a sphere of radius zero centred at a fixed default point; it does not specify a geometric excentre.

## Idea

The vertex heights give one list of lengths for the simplex. Choosing an excentre changes which reciprocal heights enter the weights with a minus sign, not the lengths themselves.

Source: Mathlib, [signed weights before normalisation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L82 "Affine.Simplex.excenterWeightsUnnorm").

## Statements

- [The sphere determined by signed reciprocal heights](sphere-from-signed-heights.md)
- [Barycentric coordinates of the incentre](incentre-in-barycentric-coordinates.md)
- [The inradius from the simplex heights](inradius-from-heights.md)
- [An excentre exists opposite each vertex](excentre-opposite-a-vertex.md)
- [When two choices of signs give the same excentre](same-excentre.md)
- [Equidistant points in the affine span of a simplex](equidistant-from-facets.md)

## In Mathlib

- [The empty sign set selects the insphere](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L357 "Affine.Simplex.insphere")
- [Centre of the sphere for a given sign set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L368 "Affine.Simplex.excenter")
- [Radius of the sphere for a given sign set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L413 "Affine.Simplex.exradius")
