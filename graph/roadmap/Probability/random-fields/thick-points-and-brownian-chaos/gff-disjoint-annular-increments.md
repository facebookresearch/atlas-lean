# Circle-average increments on disjoint annuli are independent

Let $D$ be a bounded simply connected planar domain with smooth boundary, and let $h$ be its zero-boundary GFF normalized as in the [circle-average process](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md). Put $B_z(t)=h_{e^{-t}}(z)$ for admissible radii. Let $z,w\in D$ and $t_1<t_2$, $s_1<s_2$ have their outer closed disks contained in $D$. Write $D(z,r)$ for the open disk of radius $r$ about $z$. If the annuli

$$
D(z,e^{-t_1})\setminus D(z,e^{-t_2}),\qquad D(w,e^{-s_1})\setminus D(w,e^{-s_2})
$$

are disjoint, the two increment processes $(B_z(t)-B_z(t_1))_{t_1\le t\le t_2}$ and $(B_w(s)-B_w(s_1))_{s_1\le s\le s_2}$ are independent. Each is a standard Brownian motion from zero on its corresponding time interval, with time measured from its left endpoint. The disjointness concerns the annuli carrying the increments, not the outer disks themselves.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Has Smooth Boundary](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md): $D$ is an open subset of $\mathbb C$ with smooth boundary in this sense.
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Existence of Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md): standard Brownian motion.
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Domain Markov property of the continuum GFF](../gaussian-free-field/continuum-gff-domain-markov-property.md)
- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)

## Sources

- X. Hu, J. Miller and Y. Peres, [*Thick points of the Gaussian free field*](https://doi.org/10.1214/09-AOP498), *Ann. Probab.* 38 (2010), 896–926, read in [arXiv:0902.3842v2](https://arxiv.org/pdf/0902.3842v2), §2, p. 9 for $B_z(t)=\sqrt{2\pi}F(z,e^{-t})$ and the fixed-center Brownian law; Proposition 2.3, p. 12, for independence of the increment processes on disjoint annuli.
