# Laplace transform of the overall infimum

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Laplace exponent $\psi$, let $\psi'(0+) \in [-\infty, \infty)$ be the right derivative of $\psi$ at $0$, and let $\underline X_\infty = \inf_{t \ge 0} X_t \in [-\infty, 0]$. Then for every $\beta > 0$, with $e^{-\infty} = 0$,

$$E\bigl[e^{\beta \underline X_\infty}\bigr] = \begin{cases} \psi'(0+)\,\beta/\psi(\beta) & \text{if } \psi'(0+) > 0, \\ 0 & \text{if } \psi'(0+) \le 0. \end{cases}$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$ and $\psi$.

## Proof depends on

- [Laplace transform of the infimum at an exponential time](laplace-transform-of-the-infimum-at-an-exponential-time.md): the identity is the limit as $q \downarrow 0$ of $E[e^{\beta \underline X_{\mathbf e_q}}] = \frac{q}{\Phi(q)}\frac{\beta - \Phi(q)}{\psi(\beta) - q}$, where $\mathbf e_q$ is exponentially distributed with rate $q$ and independent of $X$.
- [The Laplace exponent is strictly convex and unbounded](laplace-exponent-is-strictly-convex-and-unbounded.md): $\Phi(0) > 0$ if and only if $\psi'(0+) < 0$, so that, as $q \downarrow 0$, $q/\Phi(q)$ tends to $\psi'(0+)$ if $\psi'(0+) > 0$ and to $0$ otherwise, and $\Phi(q)$ tends to $\Phi(0)$.
- [Dominated convergence theorem for nonnegative functions](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): $E[e^{\beta \underline X_{\mathbf e_q}}] \to E[e^{\beta \underline X_\infty}]$ as $q \downarrow 0$, the integrands taking values in $[0, 1]$.

## Sources

- A. E. Kyprianou and Z. Palmowski, "A martingale review of some fluctuation theory for spectrally negative Lévy processes", in *Séminaire de Probabilités XXXVIII*, Lecture Notes in Mathematics 1857, Springer (2005), 16–29, <https://doi.org/10.1007/978-3-540-31449-3_3>, the proof of Lemma 7 on p. 23 (the limit of $q/\Phi(q)$, and the identity, obtained by letting $q$ tend to $0$ in Theorem 5, identity (10)), and Section 2, p. 18 ($\psi'(0+) = E(X_1) \in [-\infty, \infty)$).
- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, the proof of Theorem 2.1, identity (2.10) (the case $\psi'(0+) > 0$, from (2.7) as $q \downarrow 0$).
