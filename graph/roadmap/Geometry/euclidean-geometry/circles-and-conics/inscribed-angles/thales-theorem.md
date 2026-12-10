# Thales’ theorem: the sphere on a diameter

Let $A,B,X$ be points in an affine space modelled on a real inner product space with its induced distance $d$. Let $M$ be the midpoint of $A,B$. The ordinary, unoriented angle at $X$ is a right angle exactly when $X$ lies on the sphere with diameter endpoints $A,B$:

$$
\angle AXB=\frac{\pi}{2}\quad\Longleftrightarrow\quad d(X,M)=\frac{d(A,B)}{2}.
$$

There is no dimension or distinctness restriction, including on the diameter endpoints. The angle is taken to be $\pi/2$ when either side has length zero.

## Sources

- J. Casey, *The First Six Books of the Elements of Euclid*, 3rd ed. (1885), [Book III, Proposition 31(1)](https://www.gutenberg.org/files/21076/21076-pdf.pdf#page=100): the plane semicircle theorem.
- Mathlib, [the precise statement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Sphere.lean#L100 "EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter").
