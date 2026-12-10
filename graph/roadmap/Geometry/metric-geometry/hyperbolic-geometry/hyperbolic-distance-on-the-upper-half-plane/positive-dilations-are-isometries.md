# Positive dilations preserve the hyperbolic distance

Let $\mathbb H=\{z\in\mathbb C : \operatorname{Im} z>0\}$ be the upper half-plane with its [hyperbolic distance](hyperbolic-distance-formula.md) $d_{\mathbb H}$. For every real number $a>0$, the dilation $z\mapsto az$ maps $\mathbb H$ to itself and preserves $d_{\mathbb H}$: for all $z,w\in\mathbb H$,

$$d_{\mathbb H}(az,aw)=d_{\mathbb H}(z,w).$$

## Sources

- [Mathlib, `Analysis.Complex.UpperHalfPlane.Metric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/Metric.lean#L320 "UpperHalfPlane.isometry_pos_mul").
- C. Walkden, *MATH32051 Hyperbolic Geometry*, lecture notes, University of Manchester, version of 18 September 2019, [PDF](https://personalpages.manchester.ac.uk/staff/charles.walkden/hyperbolic-geometry/hyperbolic_geometry_1920.pdf): the dilations $z\mapsto kz$ with $k>0$ are among the Möbius transformations of $\mathbb H$ listed in §3.5, and Proposition 4.1.2 shows that every Möbius transformation of $\mathbb H$ preserves $d_{\mathbb H}$.
