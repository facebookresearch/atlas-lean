# Subcritical convergence of Brownian multiplicative chaos

Let $D\subset\mathbb C$ be bounded, open and simply connected, and let standard planar Brownian motion start at $x_0\in D$ and stop at its first exit from $D$. Fix $0<\gamma<2$. Use the continuous circle-local-time version in [Jego’s approximations](jego-brownian-multiplicative-chaos-measure.md), so $\mu_\varepsilon^\gamma$ is the exponential measure and $\nu_\varepsilon^\gamma$ is the measure marked by the height above $\gamma\log(1/\varepsilon)$. Extend $\nu_\varepsilon^\gamma$ by zero at $+\infty$.

As $\varepsilon\downarrow0$, $\mu_\varepsilon^\gamma$ and $\nu_\varepsilon^\gamma$ converge in probability in the vague topologies on $D$ and $D\times(\mathbb R\cup\{+\infty\})$, respectively, to random Borel measures $\mu^\gamma$ and $\nu^\gamma$. The mark space has its usual extended-real topology; vague convergence tests against continuous compactly supported functions. For each fixed Borel $A\subseteq D$ and $b\in\mathbb R$, the masses $\mu_\varepsilon^\gamma(A)$ and $\nu_\varepsilon^\gamma(A\times(b,+\infty])$ converge in $L^1$ to the corresponding limiting masses.

## Depends on

- [Jego’s Brownian multiplicative chaos approximations](jego-brownian-multiplicative-chaos-measure.md)
- [Joint continuity of planar Brownian circle local times](jego-circle-local-time-continuity.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [First-moment estimates for the Brownian chaos cutoffs](jego-brownian-chaos-cutoff-first-moments.md)
- [Second-moment bounds for the truncated Brownian chaos masses](jego-truncated-brownian-chaos-second-moments.md)
- [Cauchy estimate and tail comparison for the truncated Brownian chaos](jego-truncated-brownian-chaos-cauchy.md)

## Expansion

Record the removal of the good-event cutoffs in Proposition 6.1, including the order of removing the spatial and terminal-height cutoffs. State the criterion used in the proof of Theorem 1.1 to turn convergence of masses on the generating sets into convergence in probability of random measures in the vague topology.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), §1.1, (1.1)–(1.2), pp. 2–3, Theorem 1.1, p. 3; §6, Proposition 6.1 and the proof of Theorem 1.1, pp. 31–32. Proposition 6.1 gives the fixed-set and upper-tail $L^1$ convergence, not convergence in total variation.
