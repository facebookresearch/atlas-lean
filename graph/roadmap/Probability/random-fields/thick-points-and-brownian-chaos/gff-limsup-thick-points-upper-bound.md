# Upper bound for the limsup thick-point set of the planar GFF

Let $D$ be a bounded simply connected planar domain with smooth boundary, and let $h$ be its zero-boundary GFF with the [normalized, jointly continuous circle averages](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md) $h_r(z)$. For a fixed $\gamma\ge0$, let $\mathcal T_\gamma^+$ be the [limsup thick-point set](thick-points-of-planar-gff.md), where $\limsup_{r\downarrow0}h_r(z)/\log(1/r)\ge\gamma$.

If $0\le\gamma\le2$, then $\dim_{\mathrm H}\mathcal T_\gamma^+\le 2-\gamma^2/2$ almost surely. If $\gamma>2$, then $\mathcal T_\gamma^+$ is almost surely empty.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Has Smooth Boundary](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md): $D$ is an open subset of $\mathbb C$ with smooth boundary in this sense.
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md): $\dim_{\mathrm H}$ is the Hausdorff dimension, the infimum of nonnegative exponents at which the Hausdorff measure is zero.

## Proof depends on

- [Small-scale modulus of continuity of planar GFF circle averages](gff-circle-average-small-scale-modulus.md)
- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Gaussian concentration for linear functions](../../concentration-inequalities/gaussian-concentration-for-linear-functions/gaussian-linear-tail.md): the single-coordinate Gaussian tail bound suffices in the covering argument.
- [Volumetric covering bound for Euclidean balls](../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)
- [First Borel–Cantelli lemma for outer measures](../../foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Subsets of the plane have Hausdorff dimension at most two](../../../MeasureTheory/geometric-measure-theory/falconer-distance-set-problem/planar-falconer-threshold/dim-h-plane-le-two.md)

## Sources

- X. Hu, J. Miller and Y. Peres, [*Thick points of the Gaussian free field*](https://doi.org/10.1214/09-AOP498), *Ann. Probab.* 38 (2010), 896–926, read in [arXiv:0902.3842v2](https://arxiv.org/pdf/0902.3842v2): §3.1, Lemma 3.1, pp. 12–13, with $a=\gamma^2/2$; the comparison of radii using (2.4), the Gaussian bound of Appendix A, Lemma A.4, and the covering estimate (3.1).
