# An angle test for concyclicity

Let $A,B,X,Y$ be points of an oriented Euclidean plane, with $A,X,B$ not collinear. Suppose the directed angles subtended by $A,B$ at $X$ and $Y$ agree modulo $\pi$: in terms of angles modulo $2\pi$, suppose

$$
2\measuredangle AXB=2\measuredangle AYB.
$$

Then there is a circle through $A,B,X,Y$. The statement does not require $Y\ne X$. Directed angles with a zero side are taken to be zero.

## Sources

- J. Casey, *The First Six Books of the Elements of Euclid*, 3rd ed. (1885), [Book III, Proposition 21, Corollary 1](https://www.gutenberg.org/files/21076/21076-pdf.pdf#page=94): the classical same-side converse.
- Mathlib, [the precise statement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Sphere.lean#L580 "EuclideanGeometry.concyclic_of_two_zsmul_oangle_eq_of_not_collinear").
