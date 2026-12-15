# Brown–Low asymptotic equivalence of homoscedastic Gaussian regression on a uniform design and white noise

With a constant noise level $\gamma$, design points $i/(n+1)$ on $[0, 1]$, and Brown and Low's uniform smoothness condition, the Gaussian regression experiments $Y_{ni} = f(i/(n+1)) + \gamma\,\varepsilon_{ni}$ and the white-noise experiments $dY_t = f(t)\,dt + \gamma n^{-1/2}\,dW_t$ are asymptotically equivalent.

Let $\gamma > 0$ and let $\Theta$ be a nonempty set of square-integrable functions $f : [0, 1] \to \mathbb{R}$. For $f \in \Theta$ and an integer $n \ge 1$, let $\bar f_n$ be the step function

$$
\bar f_n(t) = f\!\left(\frac{i}{n+1}\right) \quad \text{for } \frac{i-1}{n} \le t < \frac{i}{n},\ i = 1, \dots, n, \qquad \bar f_n(1) = f\!\left(\frac{n}{n+1}\right),
$$

and assume the uniform smoothness condition

$$
\lim_{n \to \infty} \sup_{f \in \Theta} n \int_0^1 \bigl(f(t) - \bar f_n(t)\bigr)^2\,dt = 0.
$$

For each $n \ge 1$, define two experiments with parameter set $\Theta$:

1. $\mathcal{E}_n$, the deterministic-design Gaussian regression experiment on $I = [0, 1]$ with design points $x_{ni} = i/(n+1)$ and constant noise level $\sigma \equiv \gamma$: one observes $Y_{ni} = f\bigl(i/(n+1)\bigr) + \gamma\,\varepsilon_{ni}$, $i = 1, \dots, n$, with $\varepsilon_{n1}, \dots, \varepsilon_{nn}$ independent with law $N(0, 1)$;
2. $\mathcal{W}_n$, the Gaussian white-noise experiment with noise level $\gamma/\sqrt{n}$: one observes the path $Y_t = \int_0^t f(s)\,ds + \gamma n^{-1/2} W_t$, $t \in [0, 1]$, where $(W_t)_{t \in [0, 1]}$ is a standard Brownian motion.

Then $(\mathcal{E}_n)_{n \ge 1}$ and $(\mathcal{W}_n)_{n \ge 1}$ are asymptotically equivalent:

$$
\lim_{n \to \infty} \Delta(\mathcal{E}_n, \mathcal{W}_n) = 0.
$$

The page assumes that the design interval is $[0, 1]$, that the design distribution $H$ is uniform on it, that the noise level $\sigma$ is a constant $\gamma > 0$, and that every $f \in \Theta$ is square-integrable.

## Depends on

- [Deterministic-design Gaussian nonparametric regression experiment](deterministic-design-gaussian-regression-experiment.md)
- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Asymptotic equivalence of sequences of experiments](asymptotic-equivalence-of-experiments.md)
- [Le Cam pseudometric and experiment types](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)
- [Gaussian (normal) distribution on the real line](../../../distributions/continuous/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [Le Cam distance between experiments on one sample space is at most the supremum of their total variation norms](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-distance-on-one-sample-space-at-most-total-variation.md)
- [Total variation between white-noise laws with the same noise level](total-variation-between-white-noise-laws.md)
- [Cdf gaussian Real zero](../../../distributions/continuous/continuity-of-the-gaussian-cdf/cdf-gaussian-real-zero.md)
- [Has Deriv At std Normal cdf](../../../distributions/continuous/continuity-of-the-gaussian-cdf/has-deriv-at-std-normal-cdf.md)
- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Bin increments are sufficient for white noise with a step drift](bin-increments-are-sufficient-for-white-noise-with-step-drift.md)
- [A sufficient statistic gives an equivalent experiment](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/sufficient-statistic-gives-an-equivalent-experiment.md)
- [Joint law of a finite independent family of random variables](../../../foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Triangle inequality and pseudometric property of Le Cam distance](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/deficiency-triangle-inequality-and-pseudometric.md)

## Expansion

One prerequisite has no page: $C([0, 1])$ with the Borel σ-algebra of the uniform topology is a standard Borel space. Applying [A sufficient statistic gives an equivalent experiment](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/sufficient-statistic-gives-an-equivalent-experiment.md) to the white-noise experiment needs it. Leads: the class `StandardBorelSpace` (`Mathlib/MeasureTheory/Constructions/Polish/Basic.lean`) and the instances `ContinuousMap.instSecondCountableTopology` and `ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace` of the pinned Mathlib. A good expansion links a page for it under `## Proof depends on`.

## Sources

- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Theorem 4.1 with (4.4) and (4.5), pp. 2389–2390, and the Technical Note after its proof, p. 2391, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
