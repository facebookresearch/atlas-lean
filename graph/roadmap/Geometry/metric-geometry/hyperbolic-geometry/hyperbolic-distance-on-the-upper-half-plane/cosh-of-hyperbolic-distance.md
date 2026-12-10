# The hyperbolic cosine of the distance on the upper half-plane

Let $\mathbb H=\{z\in\mathbb C : \operatorname{Im} z>0\}$ be the upper half-plane with its [hyperbolic distance](hyperbolic-distance-formula.md) $d_{\mathbb H}$. For all $z,w\in\mathbb H$,

$$\cosh d_{\mathbb H}(z,w)=1+\frac{|z-w|^2}{2\operatorname{Im} z\,\operatorname{Im} w},$$

where $|z-w|$ is the Euclidean distance between $z$ and $w$ in $\mathbb C$.

## Sources

- [Mathlib, `Analysis.Complex.UpperHalfPlane.Metric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/Metric.lean#L67 "UpperHalfPlane.cosh_dist").
- C. Walkden, *MATH32051 Hyperbolic Geometry*, lecture notes, University of Manchester, version of 18 September 2019, [PDF](https://personalpages.manchester.ac.uk/staff/charles.walkden/hyperbolic-geometry/hyperbolic_geometry_1920.pdf): Proposition 5.5.2, formula (5.5.1).
