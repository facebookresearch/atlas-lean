# Exponential law of the supremum at an exponential time

Let $X$ be a [spectrally negative Lévy process](../spectrally-negative-levy-process.md) with Laplace exponent $\psi$ and right inverse $\Phi$, let $q > 0$, and let $\mathbf e_q$ be an exponentially distributed random variable with rate $q$, independent of $X$. Then $\overline X_{\mathbf e_q} = \sup_{0 \le s \le \mathbf e_q} X_s$ is exponentially distributed with parameter $\Phi(q)$:

$$P\bigl(\overline X_{\mathbf e_q} > x\bigr) = e^{-\Phi(q)x} \qquad \text{for every } x > 0.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](../spectrally-negative-levy-process.md)

## Proof depends on

- [The Laplace exponent is strictly convex and unbounded](../laplace-exponent-is-strictly-convex-and-unbounded.md)
- [Exponential martingale of a spectrally negative Lévy process](../exponential-martingale-of-a-spectrally-negative-levy-process.md)
- [Optional stopping for right-continuous martingales](../../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Upward creeping of a spectrally negative Lévy process](../upward-creeping-of-a-spectrally-negative-levy-process.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- A. E. Kyprianou and Z. Palmowski, "A martingale review of some fluctuation theory for spectrally negative Lévy processes", in *Séminaire de Probabilités XXXVIII*, Lecture Notes in Mathematics 1857, Springer (2005), 16–29, <https://doi.org/10.1007/978-3-540-31449-3_3>, Section 4 (the optional stopping argument and identity (8) for $q > 0$) and the proof of Theorem 4 on p. 21 (the events $\{\overline X_{\mathbf e_q} > x\}$ and $\{\tau_x^+ < \mathbf e_q\}$ agree almost surely, and $\overline X_{\mathbf e_q}$ is exponentially distributed with parameter $\Phi(q)$). The source writes $\tau_a^+ = \inf\{t \ge 0 : X_t \ge a\}$ (Section 3).
- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "The Wiener–Hopf factorization", identities (2.5) and (2.6), with $\tau_a^+ = \inf\{t \ge 0 : X_t > a\}$ from the paragraph "Creeping".
