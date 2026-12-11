# Intersecting chords theorem

Let $V$ be a real inner product space and $P$ a Euclidean affine space over $V$, with distance $|pq| = \lVert p - q
\rVert$; no finiteness of the dimension is assumed. Let $a, b, c, d, p \in P$, and suppose that:

- $a, b, c, d$ are cospherical: there are a point $o \in P$ and a real number $r$ with $|ao| = |bo| = |co| = |do| = r$;
- the unoriented angle $\angle apb$ equals $\pi$, that is, $p$ lies strictly between $a$ and $b$ on the segment
  $[a, b]$ (in particular $p \ne a$ and $p \ne b$);
- the unoriented angle $\angle cpd$ equals $\pi$, that is, $p$ lies strictly between $c$ and $d$.

Then

$$|ap| \cdot |bp| = |cp| \cdot |dp|.$$

The two chords $[a, b]$ and $[c, d]$ need not be distinct.

## Sources

Source: Mathlib, [`EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L119 "EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_pi").

Source: Euclid, *Elements*, in D. E. Joyce's online edition (Clark University, 1996–1998), [Book III, Proposition 35](https://mathcs.clarku.edu/~djoyce/elements/bookIII/propIII35.html), for two distinct chords crossing inside a plane circle.

Source: K. S. Kedlaya, *Geometry Unbound* (version of 17 January 2006), [§6.1, p. 47, Theorem 6.1.1](https://kskedlaya.org/geometryunbound/gu-060118.pdf#page=57), for a circle in the plane.

Source: Y. Zhao, *Power of a point* (Trinity Training 2011, Trinity College, Cambridge, April 2011), [p. 1, Theorem 1](https://yufeizhao.com/olympiad/power_of_a_point.pdf#page=1), the case of a point inside a circle.
