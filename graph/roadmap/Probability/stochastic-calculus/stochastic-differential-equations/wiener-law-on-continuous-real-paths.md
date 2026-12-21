# Wiener law on the space of continuous real paths

Let $B$ be a [standard real Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)
started at zero on a probability space $(\Omega,\mathcal A,P)$, with every path continuous.
Equip $W=C([0,\infty),\mathbb R)$ with the Borel σ-algebra of uniform convergence on compact intervals.
The path map $\Phi_B:\Omega\to W$, $\Phi_B(\omega)(t)=B_t(\omega)$, is measurable.
Its law $P\circ\Phi_B^{-1}$ is the same for every such Brownian motion, even on different
probability spaces. This common law is Wiener measure $\mathsf W$.

## Depends on

- [Standard Brownian motion in dimension one](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Evaluations generate the Borel σ-algebra on a continuous function space](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Gaussian distribution on the real line](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Sources

- J.-F. Le Gall, [*Intégration, Probabilités et Processus Aléatoires*](https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/IPPA2.pdf), École normale supérieure de Paris, lecture notes, September 2006 version, Définition 14.1.1 (P1)–(P2), p. 221, and §14.3, Lemme 14.3.1, Définition 14.3.1 and the argument immediately following it, pp. 226–227.
