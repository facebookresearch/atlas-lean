# Second-moment bounds for the truncated Brownian chaos masses

For a bounded simply connected domain $D$, standard planar Brownian motion from $x_0\in D$ stopped upon exiting $D$, and any $0<\gamma<2$, use the [good-event cutoffs](jego-brownian-chaos-good-events.md) with fixed $\varepsilon_0$ and $M>0$. If $\widehat\gamma>\gamma$ is sufficiently close to $\gamma$, then for Borel $A\subseteq D$ and $b\in\mathbb R$ both bounds hold:

$$
\sup_{0<\varepsilon<\varepsilon_0}\mathbb E_{x_0}\!\left[\widetilde\nu_\varepsilon^\gamma(A\times(b,\infty))^2\right]<\infty,
\qquad
\sup_{0<\varepsilon<\varepsilon_0}\mathbb E_{x_0}\!\left[\widetilde\mu_\varepsilon^\gamma(A)^2\right]<\infty.
$$

The second bound uses the additional terminal window in the exponential cutoff. Neither bound asserts a uniform second moment for the untruncated measures.

## Depends on

- [Good-event cutoffs for Brownian multiplicative chaos](jego-brownian-chaos-good-events.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [First-moment estimates for the Brownian chaos cutoffs](jego-brownian-chaos-cutoff-first-moments.md)

## Expansion

Record the planar strong Markov property for the killed paths, the near-diagonal estimate from (4.3)–(4.5), the joint three-circle excursion estimate in the proof of Proposition 4.1, and the two-point integrable bound at a slope close to $\gamma$. For the exponential mass include the comparison of (4.17) and (4.18) under its terminal window.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), §4, Propositions 4.1–4.2, (4.1)–(4.2), p. 19; their proofs, pp. 19–26.
