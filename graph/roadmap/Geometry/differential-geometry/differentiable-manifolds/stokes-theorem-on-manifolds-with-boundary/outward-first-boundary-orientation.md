# Outward-first orientation of the boundary

Let $M$ be a Hausdorff, second-countable, oriented smooth real manifold with boundary of dimension $n = k + 1 \ge 1$, and let its boundary $\partial M$ carry a smooth $k$-manifold structure for which the inclusion $\partial M \to M$ is smooth, with injective differential whose image at each $p \in \partial M$ is the kernel of $dt_p$ for every compatible smooth half-space chart containing $p$, with inward coordinate $t \ge 0$. Then:

1. a tangent vector $v \in T_pM$ at $p \in \partial M$ is *outward* if and only if $dt_p(v) < 0$ in every such chart;
2. there is exactly one smooth orientation of $\partial M$ such that, at every $p \in \partial M$, for every ordered basis $(w_1, \ldots, w_k)$ of $T_p\partial M$ and every outward vector $v$, the sign of $(w_1, \ldots, w_k)$ in $T_p\partial M$ equals the sign in $T_pM$ of the ordered basis obtained by prepending $v$ to the images of the $w_i$ under the inclusion differential.

For $k = 0$ the boundary basis is empty and the second condition compares the sign of the point with the sign of $v$ alone. The orientation needs no choice of metric.

## Sources

- R. Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), revised 2017, §9.1, including Example 9.6 for the last-coordinate half-space.
- L. Sadun, [*Notes on Differential Forms*](https://arxiv.org/abs/1604.07862v1), chapter 2, §1, p. 13.
- [Tau Ceti differential-geometry roadmap, §5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L1648-L1672), for the outward-first characterization, its first-coordinate model and the signs of interval endpoints. The hypotheses that $M$ is Hausdorff and second countable and that the boundary's smooth structure, its smooth inclusion and its tangent spaces as the kernels of $dt$ are given are this page's.
