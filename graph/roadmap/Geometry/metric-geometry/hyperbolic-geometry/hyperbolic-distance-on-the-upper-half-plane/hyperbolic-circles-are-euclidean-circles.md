# Hyperbolic circles in the upper half-plane are Euclidean circles

Let $\mathbb H=\{z\in\mathbb C : \operatorname{Im} z>0\}$ be the upper half-plane with its [hyperbolic distance](hyperbolic-distance-formula.md) $d_{\mathbb H}$. Let $z\in\mathbb H$ and $r\in\mathbb R$. Viewed as a subset of $\mathbb C$, the hyperbolic circle $\{w\in\mathbb H : d_{\mathbb H}(w,z)=r\}$ equals the Euclidean circle

$$\bigl\{u\in\mathbb C : |u-c|=\operatorname{Im} z\,\sinh r\bigr\},\qquad c=\operatorname{Re} z+i\,\operatorname{Im} z\cosh r,$$

with centre $c$ on the vertical line through $z$, and radius $\operatorname{Im} z\sinh r$. The statement covers every real $r$: for $r=0$ both sets are $\{z\}$, and for $r<0$ both are empty.

## Sources

- [Mathlib, `Analysis.Complex.UpperHalfPlane.Metric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/Metric.lean#L298 "UpperHalfPlane.image_coe_sphere").
- C. Walkden, *MATH32051 Hyperbolic Geometry*, lecture notes, University of Manchester, version of 18 September 2019, [PDF](https://personalpages.manchester.ac.uk/staff/charles.walkden/hyperbolic-geometry/hyperbolic_geometry_1920.pdf): Exercise 5.4 (in §5.5) asks to show that a hyperbolic circle is a Euclidean circle with another centre and radius.
