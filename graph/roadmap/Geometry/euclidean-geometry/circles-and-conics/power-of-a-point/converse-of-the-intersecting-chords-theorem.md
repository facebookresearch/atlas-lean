# Converse of the intersecting chords theorem

Let $V$ be a real inner product space and $P$ a Euclidean affine space over $V$, with distance $|pq| = \lVert p - q
\rVert$; no finiteness of the dimension is assumed. Let $p_1, p_2, p_3, p_4, p \in P$, and suppose that:

- $|p_1 p| \cdot |p_2 p| = |p_3 p| \cdot |p_4 p|$;
- the unoriented angle $\angle p_1 p p_2$ equals $\pi$, that is, $p$ lies strictly between $p_1$ and $p_2$;
- the unoriented angle $\angle p_3 p p_4$ equals $\pi$, that is, $p$ lies strictly between $p_3$ and $p_4$;
- the points $p_1$, $p$, $p_3$ are not collinear.

Then $p_1, p_2, p_3, p_4$ are cospherical: there are a point $o \in P$ and a real number $r$ with
$|p_1 o| = |p_2 o| = |p_3 o| = |p_4 o| = r$.

## Sources

Source: Mathlib, [`EuclideanGeometry.cospherical_of_mul_dist_eq_mul_dist_of_angle_eq_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L168 "EuclideanGeometry.cospherical_of_mul_dist_eq_mul_dist_of_angle_eq_pi").

Source: Y. Zhao, *Power of a point* (Trinity Training 2011, Trinity College, Cambridge, April 2011), [p. 2, Theorem 2](https://yufeizhao.com/olympiad/power_of_a_point.pdf#page=2), case (1), where the common point of the two lines lies on both segments, for four distinct points in the plane.

Source: K. S. Kedlaya, *Geometry Unbound* (version of 17 January 2006), [§6.1, p. 48, Fact 6.1.2](https://kskedlaya.org/geometryunbound/gu-060118.pdf#page=58), for two lines meeting in the Euclidean plane: equality of the signed products implies that the four points are concyclic.
