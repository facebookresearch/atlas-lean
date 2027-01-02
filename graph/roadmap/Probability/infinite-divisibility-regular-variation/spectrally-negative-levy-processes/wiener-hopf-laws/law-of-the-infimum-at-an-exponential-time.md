# Law of the infimum at an exponential time

Let $X$ be a [spectrally negative Lévy process](../spectrally-negative-levy-process.md) with right inverse $\Phi$ and [$q$-scale function](../scale-function.md) $W^{(q)}$, let $q > 0$, and let $\mathbf e_q$ be an exponentially distributed random variable with rate $q$, independent of $X$. Then $\underline X_{\mathbf e_q} = \inf_{0 \le s \le \mathbf e_q} X_s$ satisfies, for every $x \ge 0$,

$$P\bigl(-\underline X_{\mathbf e_q} \le x\bigr) = \frac{q}{\Phi(q)}\,W^{(q)}(x) - q\int_0^x W^{(q)}(y)\, dy.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](../spectrally-negative-levy-process.md)
- [Scale functions of a spectrally negative Lévy process](../scale-function.md)

## Proof depends on

- [Laplace transform of the infimum at an exponential time](laplace-transform-of-the-infimum-at-an-exponential-time.md)
- [Existence and uniqueness of scale functions](../existence-and-uniqueness-of-scale-functions.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Corollary 2.2 with its proof, identity (2.16), written there as $P(-\underline X_{\mathbf e_q} \in dx) = \frac{q}{\Phi(q)} W^{(q)}(dx) - qW^{(q)}(x)\, dx$ for $x \ge 0$, and the sketch proof of Theorem 2.6 (i), identity (2.32), which writes it with the distribution function of $-\underline X_{\mathbf e_q}$.
- A. E. Kyprianou and Z. Palmowski, "A martingale review of some fluctuation theory for spectrally negative Lévy processes", in *Séminaire de Probabilités XXXVIII*, Lecture Notes in Mathematics 1857, Springer (2005), 16–29, <https://doi.org/10.1007/978-3-540-31449-3_3>, Section 7, the display before (20) (the same identity of measures, read from Theorem 5 with (17) and (18)); the source works with the left-continuous version of $W^{(q)}$ (Section 9), which has the same measure $W^{(q)}(dx)$.
