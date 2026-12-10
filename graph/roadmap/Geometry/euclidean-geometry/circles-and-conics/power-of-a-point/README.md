# Power of a point

Let $s$ be a sphere with centre $c$ and radius $r \in \mathbb R$ (possibly zero or negative) in a Euclidean affine
space $P$ over a real inner product space, of any dimension. The power of a point $p \in P$ with respect to $s$ is the
real number $\Pi_s(p) = |pc|^2 - r^2$, where $|pc|$ is the distance from $p$ to $c$.

## Idea

For a sphere of radius $r \ge 0$, the power of $p$ is positive when $p$ lies outside the sphere, zero when $p$ lies on
it and negative when $p$ lies inside it. Its main use is that it measures every secant through $p$ in the same way: if a
line through $p$ meets the sphere at $a$ and $b$, the product $|pa| \cdot |pb|$ equals $\lvert \Pi_s(p) \rvert$,
whichever such line is chosen. Comparing two secants gives the intersecting chords theorem, for $p$ inside the sphere,
and the intersecting secants theorem, for $p$ outside it; for a tangent from $p$ touching the sphere at $t$, the
square $|pt|^2$ equals $\Pi_s(p)$, which gives the tangent–secant theorem. In the plane, the intersecting chords
theorem, the tangent–secant theorem and its converse are Propositions 35, 36 and 37 of Book III of Euclid's
*Elements*; that converse is a test for tangency. The converse of the intersecting chords theorem is a different
statement, a test for four points to lie on one circle.

## Statements

- [Power of a point with respect to a sphere](power-of-a-point.md)
- [Product of distances to a sphere along a line](product-of-distances-equals-absolute-power.md): for $a$ and $b$ on
  the sphere and $p$ on the line through them, $|pa| \cdot |pb| = \lvert \Pi_s(p) \rvert$.
- [Intersecting chords theorem](intersecting-chords-theorem.md)
- [Converse of the intersecting chords theorem](converse-of-the-intersecting-chords-theorem.md)
- [Intersecting secants theorem](intersecting-secants-theorem.md)
- [Tangent–secant theorem](tangent-secant-theorem.md)
- [Tangent length and the power of a point](tangent-length-and-power.md): for $t$ on the sphere, the affine span of
  $p$ and $t$ is tangent at $t$ exactly when $|pt|^2 = \Pi_s(p)$.

## In Mathlib

- [The power is zero exactly on the sphere](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L229 "EuclideanGeometry.Sphere.power_eq_zero_iff_mem_sphere"),
  [positive exactly outside it](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L234 "EuclideanGeometry.Sphere.power_pos_iff_radius_lt_dist_center")
  and [negative exactly inside it](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L239 "EuclideanGeometry.Sphere.power_neg_iff_dist_center_lt_radius"),
  for a sphere of nonnegative radius.
- The signed forms of the product of distances: it equals
  [the power for a point outside or on the sphere](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L278 "EuclideanGeometry.Sphere.mul_dist_eq_power_of_radius_le_dist_center")
  and [minus the power for a point inside or on it](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L289 "EuclideanGeometry.Sphere.mul_dist_eq_neg_power_of_dist_center_le_radius").
- [Chords and secants through a common point of two lines](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L109 "EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical"):
  for cospherical $a, b, c, d$ and $p$ on both lines $ab$ and $cd$, $|ap| \cdot |bp| = |cp| \cdot |dp|$.

## Sources

Source: Euclid, *Elements*, in D. E. Joyce's online edition (Clark University, 1996–1998), [Book III, Propositions 35–37](https://mathcs.clarku.edu/~djoyce/elements/bookIII/bookIII.html).

Source: K. S. Kedlaya, *Geometry Unbound* (version of 17 January 2006), [§6.1, pp. 47–48](https://kskedlaya.org/geometryunbound/gu-060118.pdf#page=57).

Source: Y. Zhao, *Power of a point* (Trinity Training 2011, Trinity College, Cambridge, April 2011), [pp. 1–2](https://yufeizhao.com/olympiad/power_of_a_point.pdf#page=1).
