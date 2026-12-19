# Limit of the tilted scale functions as $q$ tends to zero

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Laplace exponent $\psi$ and right inverse $\Phi$, and suppose $\psi'(0+) = 0$. For $q > 0$ let $W_{\Phi(q)}$ be the scale function of $X$ under the [tilted measure](exponential-change-of-measure.md) $P^{\Phi(q)}$, read as the distribution function of a measure $W_{\Phi(q)}(dx)$ on $[0, \infty)$, and suppose that for every $\beta > 0$

$$\int_{[0,\infty)} e^{-\beta x}\, W_{\Phi(q)}(dx) = \frac{\beta}{\psi(\beta + \Phi(q)) - q}.$$

Then there is a measure $W^*$ on $[0, \infty)$ with $\int_{[0,\infty)} e^{-\beta x}\, W^*(dx) = \beta/\psi(\beta)$ for every $\beta > 0$, and $W_{\Phi(q)}(x) \to W^*[0, x]$ as $q \downarrow 0$ at every $x \ge 0$ with $W^*(\{x\}) = 0$.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$, $\psi$ and $\Phi$.
- [Exponential change of measure for a spectrally negative Lévy process](exponential-change-of-measure.md): the tilted measures.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): the scale function $W_{\Phi(q)}$.

## Proof depends on

- [The Laplace exponent is strictly convex and unbounded](laplace-exponent-is-strictly-convex-and-unbounded.md): $\psi'(0+) = 0$ gives $\Phi(0) = 0$ and $\Phi(q) \downarrow 0$ as $q \downarrow 0$, so the transforms converge to $\omega(\beta) = \beta/\psi(\beta)$ for every $\beta > 0$.
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md): fix $0 < \beta_1 < \beta_0$. The finite measures $\mu_q(dx) = e^{-\beta_0 x}W_{\Phi(q)}(dx)$ have masses converging to $\omega(\beta_0) > 0$, and $\mu_q((K, \infty))$ $\le e^{-(\beta_0 - \beta_1)K} \int e^{-\beta_1 x}W_{\Phi(q)}(dx)$, which is bounded uniformly for small $q$ and tends to $0$ as $K \to \infty$. So the normalized measures are tight on $[0, \infty)$, and along every sequence $q_n \downarrow 0$ a subsequence converges weakly to some finite $\mu$. Since $x \mapsto e^{-(\beta - \beta_0)x}$ is bounded and continuous for $\beta \ge \beta_0$, $\int e^{-(\beta - \beta_0)x}\mu(dx) = \omega(\beta)$ for every $\beta \ge \beta_0$.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transforms-at-the-nonnegative-integers/laplace-values-at-integers-determine-finite-measures.md): any two subsequential limits $\mu$ have the same transforms at $\beta = \beta_0 + k$, $k = 0, 1, 2, \dots$, so they coincide and the whole family converges weakly to $\mu$. Put $W^*(dx) = e^{\beta_0 x}\mu(dx)$; it does not depend on $\beta_0$ by the same uniqueness, so its transform is $\omega(\beta)$ for every $\beta > 0$. Weak convergence gives $\mu_q([0, x]) \to \mu([0, x])$ at every $x$ with $\mu(\{x\}) = 0$, and the same holds after integrating $e^{\beta_0 y}$ over $[0, x]$, which gives $W_{\Phi(q)}(x) \to W^*[0, x]$.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, proof of Theorem 2.1, the paragraph after (2.13), where the convergence is deduced from the extended continuity theorem for Laplace transforms (W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, Theorem XIII.1.2a).
