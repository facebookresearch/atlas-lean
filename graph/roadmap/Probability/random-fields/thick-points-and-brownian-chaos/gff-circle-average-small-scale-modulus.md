# Small-scale modulus of continuity of planar GFF circle averages

Let $D$ be a bounded simply connected planar domain with smooth boundary and let $h_r(z)$ be the [circle-average process](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md) of the zero-boundary GFF, normalized to have variance $\log(1/r)+O(1)$ at a fixed interior point. It has a continuous modification, that is, a process $\tilde h$, continuous in $(z,r)$, with $\tilde h_r(z)=h_r(z)$ almost surely for each fixed admissible $(z,r)$, with the following property. For each fixed $0<\alpha<1/2$, $\epsilon>0$, and $\zeta>0$, there is an almost surely finite random $M$ such that

$$
|h_r(z)-h_s(w)|\le M\bigl(\log(1/r)\bigr)^\zeta\,\frac{(|z-w|+|r-s|)^\alpha}{r^{\alpha+\epsilon}}
$$

simultaneously for $z,w\in D$ and $0<r,s\le1/2$ with $1/2\le r/s\le2$ and with both closed averaging disks contained in $D$. Here $h_r(z)$ and $h_s(w)$ denote the modified values.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Has Smooth Boundary](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md): $D$ is an open subset of $\mathbb C$ with smooth boundary in this sense.
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)

## Expansion

Separate the circle-average increment covariance calculation in the proof of Proposition 2.1, pp. 9–10, from the scale-dependent Kolmogorov–Čentsov estimate in Appendix C, Lemma C.1, pp. 29–31. Include the Gaussian moment bound and the uniform estimate for comparable radii, not just Hölder continuity on a compact set bounded away from radius zero.

## Sources

- X. Hu, J. Miller and Y. Peres, [*Thick points of the Gaussian free field*](https://doi.org/10.1214/09-AOP498), *Ann. Probab.* 38 (2010), 896–926, read in [arXiv:0902.3842v2](https://arxiv.org/pdf/0902.3842v2): Proposition 2.1 and (2.4), pp. 9–10, restricted here to radii at most $1/2$; Appendix C, Lemma C.1, pp. 29–31.
- N. Berestycki and E. Powell, [*Gaussian Free Field and Liouville Quantum Gravity*](https://doi.org/10.1017/9781009405492), read in [arXiv:2404.16642v2](https://arxiv.org/pdf/2404.16642v2), §1.13, Lemma 1.62, p. 52, with the normalized circle averages and the disk-containment condition.
