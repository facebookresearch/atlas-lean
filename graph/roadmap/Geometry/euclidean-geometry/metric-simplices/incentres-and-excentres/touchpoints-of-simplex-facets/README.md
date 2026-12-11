# Touchpoints of simplex facets

Let $A_0,\ldots,A_n$ be the affinely independent vertices of an $n$-simplex, $n\ge 1$, in an affine space whose metric comes from a real inner product on its translation space. Choose a set $J$ of vertex indices and a vertex $A_i$. The touchpoint for $J$ opposite $A_i$ is the orthogonal projection of the $J$-excentre onto the affine span of the other vertices. The empty set selects the incentre. When the signed sum of reciprocal heights for $J$ vanishes (negative signs on $J$), the excentre used by this definition is a default point.

## Idea

Think of dropping a perpendicular from the centre to a facet. The target of the projection is the entire affine span of the facet, not just the bounded face between its vertices.

Source: Mathlib, [the touchpoint projection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L779 "Affine.Simplex.touchpoint").

## Statements

- [Projecting the excentre onto a facet span](projecting-the-excentre.md)
- [Distance from an excentre to a touchpoint](exradius-as-distance.md)
- [Characterising the point of tangency on a facet span](point-of-tangency.md)
- [The insphere touches the relative interior of each facet](insphere-touches-inside-facet.md)

## Background

- [Inscribed and escribed spheres of simplices](../inscribed-and-escribed-spheres-of-simplices/README.md)
