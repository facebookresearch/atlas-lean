# Ehrhart series of a convex lattice polygon

Let $P$ be a closed convex polygon in $\mathbb R^2$ with nonempty interior and
vertices in $\mathbb Z^2$. Denote its area by $A$ and its number of boundary
lattice points by $B$. Write $nP=\{nx:x\in P\}$. With $z$ a formal variable,
the generating series for the lattice-point counts of these dilates is

$$
\sum_{n\ge 0}|nP\cap\mathbb Z^2|\,z^n
=\frac{1+(A+\tfrac{B}{2}-2)z+(A-\tfrac{B}{2}+1)z^2}{(1-z)^3}.
$$

Source: Matthias Beck and Sinai Robins, *Computing the Continuous Discretely*,
2nd ed. (19 June 2020), [§2.6, Theorem 2.9(c), pp. 42–43](https://matthbeck.github.io/papers/ccd.pdf#page=58),
for the series with constant term 1; [§3.4, p. 69](https://matthbeck.github.io/papers/ccd.pdf#page=85),
for the interpretation of that term as counting the origin in the height-zero slice.

## Depends on

- [Lattice polytopes](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/lattice-polytope.md)
- [Number of boundary lattice points](boundary-pts.md)
- [Lattice-point count of a real dilate](../lattice-points-in-dilated-regions/lattice-enumerator.md)

## Proof depends on

- [Ehrhart polynomial of a convex lattice polygon](polygon-ehrhart-polynomial.md)
