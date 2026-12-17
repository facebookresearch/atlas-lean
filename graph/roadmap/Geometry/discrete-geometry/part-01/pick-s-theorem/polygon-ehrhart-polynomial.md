# Ehrhart polynomial of a convex lattice polygon

Let $P$ be a closed convex polygon with nonempty interior in $\mathbb R^2$ and
vertices in $\mathbb Z^2$. Write $A$ for its area and $B$ for the number of
lattice points on its boundary. For every nonnegative integer $n$, the number
of lattice points in $nP=\{nx:x\in P\}$, including its boundary, is

$$
|nP\cap\mathbb Z^2| = A n^2 + \tfrac{B}{2}n + 1.
$$

Source: Matthias Beck and Sinai Robins, *Computing the Continuous Discretely*,
2nd ed. (19 June 2020), [§2.6, Theorem 2.9(a), pp. 42–43](https://matthbeck.github.io/papers/ccd.pdf#page=58),
for the count on positive integer dilates; [§3.4, p. 69](https://matthbeck.github.io/papers/ccd.pdf#page=85),
for the interpretation of the constant term as counting the origin in the height-zero slice.

## Depends on

- [Lattice polytopes](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/lattice-polytope.md)
- [Number of boundary lattice points](boundary-pts.md)
- [Lattice-point count of a real dilate](../lattice-points-in-dilated-regions/lattice-enumerator.md)

## Proof depends on

- [Pick's theorem for convex lattice polygons](pick-convex-lattice-polygon.md)
- [Boundary lattice points under dilation](boundary-count-under-dilation.md)
