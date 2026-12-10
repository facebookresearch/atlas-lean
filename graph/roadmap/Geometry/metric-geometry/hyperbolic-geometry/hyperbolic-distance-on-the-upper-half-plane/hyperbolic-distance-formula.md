# Hyperbolic distance on the upper half-plane

Let $\mathbb H=\{z\in\mathbb C : \operatorname{Im} z>0\}$ be the upper half-plane, and write $d_{\mathbb H}$ for its hyperbolic (Poincaré) distance. For all $z,w\in\mathbb H$,

$$d_{\mathbb H}(z,w)=2\operatorname{arsinh}\frac{|z-w|}{2\sqrt{\operatorname{Im} z\,\operatorname{Im} w}},$$

where $|z-w|$ is the Euclidean distance between $z$ and $w$ in $\mathbb C$ and $\operatorname{arsinh}$ is the inverse of the hyperbolic sine. In Mathlib this identity holds by definition: it is how the distance on $\mathbb H$ is defined.

## Sources

- [Mathlib, `Analysis.Complex.UpperHalfPlane.Metric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/Metric.lean#L42 "UpperHalfPlane.dist_eq").
- C. Walkden, *MATH32051 Hyperbolic Geometry*, lecture notes, University of Manchester, version of 18 September 2019, [PDF](https://personalpages.manchester.ac.uk/staff/charles.walkden/hyperbolic-geometry/hyperbolic_geometry_1920.pdf): §2.4 defines $d_{\mathbb H}$ as the infimum of the hyperbolic lengths of paths, and Proposition 5.5.2 expresses it through [the hyperbolic cosine of the distance](cosh-of-hyperbolic-distance.md).
