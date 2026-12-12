# Intersecting secants theorem

Let $V$ be a real inner product space and $P$ a Euclidean affine space over $V$, with distance $|pq| = \lVert p - q
\rVert$; no finiteness of the dimension is assumed. Let $a, b, c, d, p \in P$, and suppose that:

- $a, b, c, d$ are cospherical: there are a point $o \in P$ and a real number $r$ with $|ao| = |bo| = |co| = |do| = r$;
- $a \ne b$ and $c \ne d$;
- the unoriented angle $\angle apb$ equals $0$, that is, $a \ne p$ and $b - p$ is a positive multiple of $a - p$:
  $a$ and $b$ lie on one open ray from $p$;
- the unoriented angle $\angle cpd$ equals $0$, that is, $c \ne p$ and $d - p$ is a positive multiple of $c - p$.

Then

$$|ap| \cdot |bp| = |cp| \cdot |dp|.$$

## Sources

Source: Mathlib, [`EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L209 "EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_zero").

Source: K. S. Kedlaya, *Geometry Unbound* (version of 17 January 2006), [§6.1, p. 47, Theorem 6.1.1](https://kskedlaya.org/geometryunbound/gu-060118.pdf#page=57), for a circle in the plane.

Source: Y. Zhao, *Power of a point* (Trinity Training 2011, Trinity College, Cambridge, April 2011), [p. 1, Theorem 1](https://yufeizhao.com/olympiad/power_of_a_point.pdf#page=1), the case of a point outside a circle.
