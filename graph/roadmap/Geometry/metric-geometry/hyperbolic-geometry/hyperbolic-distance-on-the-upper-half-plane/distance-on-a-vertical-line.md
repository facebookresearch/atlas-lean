# Hyperbolic distance between points on a vertical line

Let $\mathbb H=\{z\in\mathbb C : \operatorname{Im} z>0\}$ be the upper half-plane with its [hyperbolic distance](hyperbolic-distance-formula.md) $d_{\mathbb H}$. If $z,w\in\mathbb H$ have the same real part, $\operatorname{Re} z=\operatorname{Re} w$, then

$$d_{\mathbb H}(z,w)=\bigl|\log\operatorname{Im} z-\log\operatorname{Im} w\bigr|.$$

## Sources

- [Mathlib, `Analysis.Complex.UpperHalfPlane.Metric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/Metric.lean#L203 "UpperHalfPlane.dist_of_re_eq").
- C. Walkden, *MATH32051 Hyperbolic Geometry*, lecture notes, University of Manchester, version of 18 September 2019, [PDF](https://personalpages.manchester.ac.uk/staff/charles.walkden/hyperbolic-geometry/hyperbolic_geometry_1920.pdf): Proposition 4.2.1 (the points $ia$ and $ib$ on the imaginary axis).
