# The alternate segment theorem

In an oriented Euclidean plane, let $A,B,X$ lie on a circle, with $X\ne A$ and $X\ne B$. Let $T\ne A$ be a point such that the line $AT$ is tangent to the circle at $A$. The directed angle from the tangent ray $AT$ to $AB$ agrees modulo $\pi$ with the inscribed angle from $XA$ to $XB$. Equivalently, in angles modulo $2\pi$,

$$
2\measuredangle TAB=2\measuredangle AXB.
$$

Either tangent direction is allowed. The points $A$ and $B$ may coincide, with a directed angle taken to be zero if either side has length zero.

## Sources

- J. Casey, *The First Six Books of the Elements of Euclid*, 3rd ed. (1885), [Book III, Proposition 32](https://www.gutenberg.org/files/21076/21076-pdf.pdf#page=101): the classical tangent–chord theorem.
- Mathlib, [the precise statement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Sphere.lean#L306 "EuclideanGeometry.Sphere.two_zsmul_oangle_tangent_eq").
