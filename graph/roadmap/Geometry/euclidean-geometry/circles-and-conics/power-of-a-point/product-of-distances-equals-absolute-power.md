# Product of distances to a sphere along a line

Let $V$ be a real inner product space and $P$ a Euclidean affine space over $V$, with distance $|pq| = \lVert p - q
\rVert$; no finiteness of the dimension is assumed. Let $s$ be a sphere in $P$ with centre $c \in P$ and radius
$r \in \mathbb R$ (its points are the $x$ with $|xc| = r$), and write $\Pi_s(p) = |pc|^2 - r^2$ for the power of a
point $p$ with respect to $s$. Let $a$ and $b$ be points of $s$, and let $p$ be a point of the line through $a$ and $b$,
the affine span of $\{a, b\}$ (when $a = b$ this is the single point $a$, so that $p = a$). Then

$$|pa| \cdot |pb| = \lvert \Pi_s(p) \rvert.$$

## Sources

Source: Mathlib, [`EuclideanGeometry.Sphere.mul_dist_eq_abs_power`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L255 "EuclideanGeometry.Sphere.mul_dist_eq_abs_power").

Source: K. S. Kedlaya, *Geometry Unbound* (version of 17 January 2006), [§6.1, p. 47, Theorem 6.1.1 and the discussion after it](https://kskedlaya.org/geometryunbound/gu-060118.pdf#page=57), for a circle in the plane, with signed products of lengths.
