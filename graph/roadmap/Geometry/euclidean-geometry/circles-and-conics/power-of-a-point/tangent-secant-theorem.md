# Tangent–secant theorem

Let $V$ be a real inner product space and $P$ a Euclidean affine space over $V$, with distance $|pq| = \lVert p - q
\rVert$; no finiteness of the dimension is assumed. Let $s$ be a sphere in $P$ with centre $c \in P$ and radius
$r \in \mathbb R$ (its points are the $x$ with $|xc| = r$). Let $a, b, t, p \in P$, and suppose that:

- $a$ and $b$ lie on $s$;
- $p$ lies on the line through $a$ and $b$, the affine span of $\{a, b\}$ (the single point $a$ when $a = b$);
- the line $\ell$ through $p$ and $t$, the affine span of $\{p, t\}$ (the single point $t$ when $p = t$), is tangent
  to $s$ at $t$: the point $t$ lies on $s$, and every point $x$ of $\ell$ satisfies
  $\langle x - t, t - c \rangle = 0$.

Then

$$|pt|^2 = |pa| \cdot |pb|.$$

## Sources

Source: Mathlib, [`EuclideanGeometry.Sphere.dist_sq_eq_mul_dist_of_tangent_and_secant`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L300 "EuclideanGeometry.Sphere.dist_sq_eq_mul_dist_of_tangent_and_secant").

Source: Euclid, *Elements*, in D. E. Joyce's online edition (Clark University, 1996–1998), [Book III, Proposition 36](https://mathcs.clarku.edu/~djoyce/elements/bookIII/propIII36.html), for a point outside a circle in the plane.

Source: Y. Zhao, *Power of a point* (Trinity Training 2011, Trinity College, Cambridge, April 2011), [p. 1, the special case after the proof of Theorem 1](https://yufeizhao.com/olympiad/power_of_a_point.pdf#page=1), for a point outside a plane circle, a secant through that point and a tangent from it.
