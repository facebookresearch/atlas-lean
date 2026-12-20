# Hausdorff measure lower bounds for exact GFF thick points

Let $D$ be a bounded simply connected planar domain with smooth boundary. Let $h$ be its zero-boundary GFF with the [normalized, jointly continuous circle averages](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md), and let $\mathcal T_\gamma$ be its [exact-limit circle-average thick-point set](thick-points-of-planar-gff.md) of slope $\gamma$. Write $\mathcal H^s$ for $s$-dimensional Hausdorff measure. For each fixed $0<\gamma\le2$, almost surely

$$
\mathcal H^{\,2-\gamma^2/2}(\mathcal T_\gamma)=\infty.
$$

For $\gamma=0$, almost surely $\mathcal H^2(\mathcal T_0)=\mathcal H^2(D)$. At $\gamma=2$, $\mathcal H^0$ is counting measure, so the conclusion is that the exact critical set is infinite.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Has Smooth Boundary](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md): $D$ is an open subset of $\mathbb C$ with smooth boundary in this sense.
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [Circle-average increments on disjoint annuli are independent](gff-disjoint-annular-increments.md)
- [Domain Markov property of the continuum GFF](../gaussian-free-field/continuum-gff-domain-markov-property.md)
- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Hewitt–Savage zero–one law](../../foundations/hewitt-savage-zero-one-law/hewitt-savage-zero-one-general.md)
- [The Paley–Zygmund inequality](../../concentration-inequalities/paley-zygmund.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md), for the case $\gamma=0$.

## Expansion

- State the factorial-scale perfect-point events on a compact square in §3.2, p. 14: $s_m=1/m!$, $t_m=\log(1/s_m)$, a two-sided tube of width $\sqrt{t_{m+1}-t_m}$ about drift $\gamma$ on each prescribed time interval, and the separate terminal increment envelope. Isolate the inclusion of the limiting selected squares in the exact-limit set (Lemma 3.2, pp. 14–15).
- Isolate the two-point bound on the perfect-point events at the scale separating the centers (Lemma 3.3, pp. 15–16), with the one-annulus probability estimate of Appendix A, Lemma A.3, and the independence of the retained annular increments.
- State the bounds on the mass and $(2-\gamma^2/2)$-energy of the random square measures and the finite-energy Hausdorff measure criterion used in Lemma 3.4, pp. 16–17. Distinguish the weak-limit step at positive probability, the zero–one step, and the independent-square localization and scaling for infinite measure. Keep the separate one-point/Fubini argument when $\gamma=0$ and the counting-measure conclusion when $\gamma=2$.

## Sources

- X. Hu, J. Miller and Y. Peres, [*Thick points of the Gaussian free field*](https://doi.org/10.1214/09-AOP498), *Ann. Probab.* 38 (2010), 896–926, read in [arXiv:0902.3842v2](https://arxiv.org/pdf/0902.3842v2): Theorem 1.2, p. 3; §3.2, Lemmas 3.2–3.4, pp. 14–17, with $a=\gamma^2/2$; Appendix A, Lemma A.3, for the tube probability estimate.
