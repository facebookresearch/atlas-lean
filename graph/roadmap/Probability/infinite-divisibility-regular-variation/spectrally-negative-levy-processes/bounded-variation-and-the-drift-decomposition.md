# Bounded variation and the drift decomposition

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Lévy–Khintchin triple $(\gamma, \sigma, \nu)$ and Laplace exponent $\psi$. Then $X$ has paths of bounded variation if and only if $\sigma = 0$ and $\int_{(-1, 0)} |x|\, \nu(dx) < \infty$. In that case $X$ decomposes uniquely as $X_t = \delta t - S_t$, $t \ge 0$, with $\delta > 0$ and $S$ a pure jump subordinator, and

$$\psi(\beta) = \delta\beta - \int_{(-\infty, 0)} \bigl(1 - e^{\beta x}\bigr)\, \nu(dx), \qquad \beta \ge 0.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$, its triple and $\psi$.
- [Subordinators and the Lévy–Khintchine Laplace exponent](../levy-processes-and-functional-limits/subordinators-and-laplace-exponent.md): pure jump subordinator.
- [Function of bounded variation on a set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md): bounded variation.

## Proof depends on

- [Exponential moments of a spectrally negative Lévy process](exponential-moments-of-a-spectrally-negative-levy-process.md): $\psi$ is the exponent of $E[e^{\beta X_t}]$, which the decomposition evaluates.
- [Sample-path variation of Lévy processes](../levy-processes-and-functional-limits/variation-and-activity-classification-of-levy-paths.md): general path-variation criterion.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1 (path variation, equation (2.1)) and the proof of Lemma 3.1 (the form of $\psi$ preceding equation (3.2), written there with the reflection of $\nu$ to $(0, \infty)$).
