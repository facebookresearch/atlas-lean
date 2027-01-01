# Which points of a line lie on a sphere?

Let $S$ be a sphere with center $c$ and real radius $R$ in an affine space
over a real inner product space. Take $p\in S$, any point $q$, and a point
$z$ of the affine span of $\{p,q\}$. Write $p'$ for the point given by
[the secant construction](../spheres/the-second-intersection-with-a-sphere/the-secant-construction.md)
from $p$ in direction $q-p$. Then

$$
(z=p\ \text{or}\ z=p')\quad\Longleftrightarrow\quad z\in S.
$$

The two alternatives need not be disjoint. If $q=p$, the affine span is
$\{p\}$ and the construction returns $p$ (division by zero gives zero).
A negative radius admits no $p\in S$; for $R=0$ the only such $p$ is $c$.

## Sources

- Mathlib, [`EuclideanGeometry.Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/SecondInter.lean#L110-L117).
