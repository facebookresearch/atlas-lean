# Joint continuity of planar Brownian circle local times

Let $D\subset\mathbb C$ be bounded, open and simply connected. Let $(B_s)_{s\ge0}$ be standard planar Brownian motion starting at $x_0\in D$, and let $\tau=\inf\{s\ge0:B_s\notin D\}$. For each fixed center $x\in D$ and each fixed radius $0<r<\operatorname{dist}(x,\partial D)$, take the radial semimartingale local time of $|B_s-x|$ at level $r$. Use the occupation normalization

$$
L_{x,r}(\tau)=\lim_{h\downarrow0}\frac{1}{2h}\int_0^\tau\mathbf 1_{\{r-h\le |B_s-x|\le r+h\}}\,ds,
$$

where $|\cdot|$ is the Euclidean norm, $ds$ is Lebesgue time and $\operatorname{dist}(x,\partial D)=\inf_{y\in\partial D}|x-y|$. The input to the result is defined at each fixed parameter, without assuming any joint regularity.

The process indexed by $(x,r)$ has a jointly continuous modification $\widetilde L$, which agrees with $L$ almost surely at each fixed parameter. On compact subsets of the open parameter set it is almost surely Hölder continuous of every exponent $0<\alpha<1/3$: on each compact subset the increment is bounded by a finite random constant times the Euclidean distance in the space-radius parameter raised to $\alpha$. No continuity across the boundary of this parameter set is claimed for the convention that assigns zero outside it.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Second Ray–Knight theorem for Brownian local time at inverse local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/ray-knight-second-theorem.md)

## Expansion

State the fixed-center radial semimartingale local-time existence and occupation-density formula used in §1.1, p. 2; straight-line Brownian local time is not a substitute for radial local time. State the increment bound (C.1) for the unnormalized local times, including the logarithmic factor, and the squared Bessel increment estimate (C.2). Use a continuity theorem for a three-dimensional parameter, rather than a theorem with only one time index.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), §1.1, the fixed-center occupation-local-time definition before (1.1), p. 2, and Proposition 1.1, p. 4; Appendix C, Lemmas C.1–C.2, pp. 41–42, and the use of Kolmogorov continuity on the open space-radius domain.
