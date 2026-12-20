# Weak convergence of the multipoint Brownian chaos approximations

Fix the thickness $a\in(0,2)$. Let $\mathcal S$ consist of nonempty finite sets of triples $S=\{(D_i,x_i,z_i):1\le i\le r\}$. Each $D_i$ is a bounded simply connected planar domain with boundary a finite union of analytic curves, $x_i\in D_i$, and $z_i\in\partial D_i$ is a point where the boundary is locally analytic. The exit points $z_i$ are pairwise distinct within $S$. In this setting call these domains and boundary points *nice*.

For each triple take standard Brownian motion from $x_i$ conditioned to exit $D_i$ at $z_i$ and stopped at that exit. Use the law $\mathbb P_{D_i}^{x_i,z_i}$ given by the Doob transform with the Poisson kernel $H_{D_i}(\cdot,z_i)$, the Brownian exit density with respect to arclength near $z_i$. The paths for the triples in $S$ are independent. Let $L_{u,\varepsilon}^{(i)}$ be the circle local time about $u$ up to exit of the $i$th path, in the annular occupation normalization. Set it to zero when the disk of radius $\varepsilon$ about $u$ is not contained in $D_i$.

For $0<\varepsilon<1$ define the approximating measure on Borel sets $A\subset\mathbb C$ by

$$
\mathcal M^a_{S,\varepsilon}(A)
=|\log\varepsilon|\,\varepsilon^{-a}\int_A
  \mathbf 1_{\{\sum_{i=1}^r L_{u,\varepsilon}^{(i)}\ge 2a\varepsilon |\log\varepsilon|^2\}}
  \mathbf 1_{\{L_{u,\varepsilon}^{(i)}>0\ \text{for every }i\}}\,du,
$$

where $du$ is planar Lebesgue area. As $\varepsilon\downarrow0$ these finite measures converge in probability to a finite Borel measure $\mathcal M^a_S$ in the weak topology (integration against bounded continuous functions on $\mathbb C$). Here convergence in probability for the weak topology uses a compatible metric on the space of finite Borel measures, with the probability of exceeding any fixed positive distance tending to zero.

For any finite list of indices in $\mathcal S$, use the same Brownian path every time its triple occurs, and independent paths for different triples. The joint laws of the resulting limits give the finite-dimensional laws of the family $(\mathcal M^a_S)_{S\in\mathcal S}$.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Joint continuity of planar Brownian circle local times](jego-circle-local-time-continuity.md)
- [Identification of the exit-conditioned Brownian chaos measures](jego-exit-conditioned-chaos-identification.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

None.

## Expansion

State the conditional circle-local-time construction for the killed paths using the local absolute continuity in Jego (2020), §1.2, p. 6. State the finite-dimensional laws of the common path construction, as in Jego (2023), the end of §1.2, p. 6. For the convergence proof state the fixed-thickness intersection limits of Proposition 1.2 and the mixed thick-point-window estimate used immediately before the proof of Propositions 1.1 and 1.3 in Appendix A. Identify the two approximating bounds and the thickness integral in that proof, separately from the uniqueness argument of §2.

## Sources

- A. Jego, *Characterisation of planar Brownian multiplicative chaos*, Comm. Math. Phys. 399 (2023), 971–1019, [Springer](https://doi.org/10.1007/s00220-022-04570-z); locators in the [author version](https://arxiv.org/abs/1909.05067v3), the nice-domain convention before §1.1, p. 3; §1.2, (1.3)–(1.4), the approximation after (1.4), and Proposition 1.1 and the joint-family paragraph, pp. 5–6; Appendix A, proof of Propositions 1.1 and 1.3, pp. 40–42.
- É. Aïdékon, Y. Hu and Z. Shi, *Points of infinite multiplicity of planar Brownian motion: measures and local times*, Ann. Probab. 48 (2020), 1785–1825, <https://doi.org/10.1214/19-AOP1407>; [author version](https://arxiv.org/abs/1809.07094v1), §2 and §2.1, Notation 2.1(i), (2.7), p. 8, for the exit-conditioned law.
- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; [author version](https://arxiv.org/abs/1812.01903v2), §1.1, radial local-time normalization before (1.1), p. 2, and the paragraph preceding Corollary 1.3, p. 6, for the conditional-path construction on the interiors.
