# Altitudes and heights of simplices

Let $p_0,\ldots,p_n$ be the affinely independent vertices of an $n$-simplex in a real inner product affine space with its norm distance. For $0\le i\le n$, the altitude at $p_i$ consists of the points $x$ in the affine span of all the vertices for which $x-p_i$ is perpendicular to every difference of two vertices other than $p_i$. For $n=0$ this gives just $p_0$.

## Idea

Work inside the affine span of the simplex, even when the ambient space is larger. For a simplex of positive dimension the altitude is a line; its foot is a point, and its height is a length.

## Statements

- [The altitude at a vertex](altitude.md)
- [An altitude in positive dimension is a line](dimension.md)
- [The foot of an altitude](foot.md)
- [Height above the opposite face](height.md)

## In Mathlib

- [Positivity of the height in positive dimension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Altitude.lean#L286 "Affine.Simplex.height_pos")
