# Strict convexity of the $q$-scale derivative for completely monotone jump densities

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) whose Lévy measure has a completely monotone density: $\nu(dx) = \mu(-x)\,dx$ on $(-\infty, 0)$, where $\mu \colon (0, \infty) \to [0, \infty)$ has derivatives of all orders with $(-1)^n \mu^{(n)}(y) \ge 0$ for $n = 0, 1, 2, \dots$. Then for every $q > 0$ the [$q$-scale function](scale-function.md) $W^{(q)}$ has a strictly convex derivative on $(0, \infty)$, and there is $a_0 \in [0, \infty)$ such that $W^{(q)}$ is strictly concave on $(0, a_0)$ and strictly convex on $(a_0, \infty)$.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$ and $\nu$.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$.

## Proof depends on

- [The $q$-scale function under exponential tilting](q-scale-function-under-exponential-tilting.md): $W^{(q)}(x) = e^{\Phi(q)x}W_{\Phi(q)}(x)$, with $W_{\Phi(q)}$ the scale function under the tilted measure, under which the Lévy measure $e^{\Phi(q)x}\nu(dx)$ again has a completely monotone density and $X$ drifts to $+\infty$.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiating the Bernstein representation $W_{\Phi(q)}(x) = a + bx + \int_{(0,\infty)} (1 - e^{-xt})\, \xi(dt)$ three times under the integral sign, with dominating functions $C_k \min(t, 1)$ on $(x_0/2, \infty)$.

The representation comes from the descending ladder height process, a killed subordinator whose Lévy measure has a completely monotone density, so that its Laplace exponent is a complete Bernstein function and its renewal function, equal to $W_{\Phi(q)}$ up to a constant, has a completely monotone derivative. Differentiating then gives $W^{(q)\prime\prime\prime} > 0$ on $(0, \infty)$.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Theorem 3.4 (both clauses, the second as a consequence of the first).
- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 4, Theorem 3, and its proof in Section 5.
