# Tangent length and the power of a point

Let $V$ be a real inner product space and $P$ a Euclidean affine space over $V$, with distance $|pq| = \lVert p - q
\rVert$; no finiteness of the dimension is assumed. Let $s$ be a sphere in $P$ with centre $c \in P$ and radius
$r \in \mathbb R$ (its points are the $x$ with $|xc| = r$), and write $\Pi_s(p) = |pc|^2 - r^2$ for the power of a
point $p$ with respect to $s$. Let $t$ be a point of $s$ and $p$ any point of $P$, and let $\ell$ be the line through
$p$ and $t$, the affine span of $\{p, t\}$ (the single point $t$ when $p = t$). Then $\ell$ is tangent to $s$ at $t$,
meaning that every point $x$ of $\ell$ satisfies $\langle x - t, t - c \rangle = 0$, if and only if

$$|pt|^2 = \Pi_s(p).$$

## Sources

Source: Mathlib, [`EuclideanGeometry.Sphere.isTangentAt_iff_dist_sq_eq_power`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L320 "EuclideanGeometry.Sphere.isTangentAt_iff_dist_sq_eq_power").

Source: Euclid, *Elements*, in D. E. Joyce's online edition (Clark University, 1996–1998), [Book III, Proposition 36](https://mathcs.clarku.edu/~djoyce/elements/bookIII/propIII36.html) and [Proposition 37](https://mathcs.clarku.edu/~djoyce/elements/bookIII/propIII37.html), for a point outside a circle in the plane (the tangent's square equals the product of the secant segments, and conversely).

Source: Y. Zhao, *Power of a point* (Trinity Training 2011, Trinity College, Cambridge, April 2011), [p. 2, after the definition of the power](https://yufeizhao.com/olympiad/power_of_a_point.pdf#page=2), for the forward implication only: if \(p\) is outside a plane circle and \(pt\) is tangent at \(t\), then \(|pt|^2\) equals the power of \(p\).
