# de Bruijn identity

The rate of change of the differential entropy of a random variable under additive Gaussian noise equals one half of its Fisher information.

**Theorem (de Bruijn; Stam, 1959).** Let $X$ be a real random variable with finite variance, let $Z \sim \mathcal{N}(0, 1)$ be independent of $X$, and for $t > 0$ let $X_t = X + \sqrt{t}\, Z$. Then $t \mapsto h(X_t)$ (in nats) is differentiable on $(0, \infty)$ and

$$
\frac{d}{dt} h(X_t) = \frac12 J(X_t) \quad \text{for all } t > 0,
$$

where $J$ is the Fisher information of the density of $X_t$. The same holds for random vectors in $\mathbb{R}^n$ with $Z \sim \mathcal{N}(0, I_n)$ and $J$ the trace of the Fisher information matrix.

## Expansion

The density $f_t$ of $X_t$ solves the heat equation $\partial_t f_t = \tfrac12 \partial_x^2 f_t$. Differentiating $h(X_t) = -\int f_t \log f_t$ under the integral sign (justified by Gaussian smoothing and the finite variance of $X$) and integrating by parts gives $\tfrac12 \int (\partial_x f_t)^2 / f_t$, which is $\tfrac12 J(X_t)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Smoothing by the Gaussian heat kernel and the heat equation.
- Differentiation under the integral sign and integration by parts with decay controlled by finite variance.

## Depends on

- [Differential entropy of a real random variable](../../../Probability/high-dimensional-probability/supermodularity-of-entropy-power/entropy.md)
- [Fisher information](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)

## Proof depends on

- [Differential entropy of a real random variable](../../../Probability/high-dimensional-probability/supermodularity-of-entropy-power/entropy.md)
- [Fisher information](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)
- [Differential entropy of a centred normal law](../gaussian-entropy/gauss-entropy-eq.md)

## Sources

- A. J. Stam, "Some inequalities satisfied by the quantities of information of Fisher and Shannon", *Information and Control* 2(2) (1959), 101–112, [doi:10.1016/S0019-9958(59)90348-1](https://doi.org/10.1016/S0019-9958%2859%2990348-1) (de Bruijn's identity, stated and proved for the entropy power inequality).
