# One-unit FastICA fixed-point iteration

The one-unit FastICA iteration updates a unit demixing direction on whitened data by an approximate Newton step for a smooth non-quadratic contrast function, normalized back onto the unit sphere.

**Definition.** Let $Z = Q S$ be a whitened $d$-channel linear ICA mixture ($\mathbb{E}[Z] = 0$, $\operatorname{Cov}(Z) = I_d$, $Q \in O(d)$), and let $G \in C^2(\mathbb{R})$ be a non-quadratic contrast function with first derivative $g = G'$ and second derivative $g' = G''$ (standard choices include $G(u) = u^4 / 4$, $G(u) = \frac{1}{a}\log\cosh(a u)$ for $a \in [1, 2]$, and $G(u) = -e^{-u^2/2}$). Assume $\mathbb{E}[\|Z\|_2 |g(w^{\mathsf{T}} Z)|] < \infty$ and $\mathbb{E}[|g'(w^{\mathsf{T}} Z)|] < \infty$ for every $w \in S^{d-1}$. Define the unnormalized **one-unit FastICA map** $F : S^{d-1} \to \mathbb{R}^d$ by

$$
F(w) = \mathbb{E}\bigl[Z\,g(w^{\mathsf{T}} Z)\bigr] - \mathbb{E}\bigl[g'(w^{\mathsf{T}} Z)\bigr]\,w.
$$

Whenever $F(w) \ne 0$, the **one-unit FastICA fixed-point map** $T : S^{d-1} \to S^{d-1}$ is

$$
T(w) = \frac{F(w)}{\|F(w)\|_2}.
$$

At any stationary point of $\mathbb{E}[G(w^{\mathsf{T}} Z)]$ subject to $\|w\|_2^2 = 1$, the Lagrange multiplier satisfies $\beta = \mathbb{E}[(w^{\mathsf{T}} Z) g(w^{\mathsf{T}} Z)]$, and approximating $\mathbb{E}[Z Z^{\mathsf{T}} g'(w^{\mathsf{T}} Z)] \approx \mathbb{E}[Z Z^{\mathsf{T}}]\mathbb{E}[g'(w^{\mathsf{T}} Z)] = \mathbb{E}[g'(w^{\mathsf{T}} Z)] I_d$ reduces the Newton step on the sphere to $T$.

## Depends on

- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)

## Proof depends on

- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)

## Sources

- A. Hyvärinen, "Fast and robust fixed-point algorithms for independent component analysis", *IEEE Transactions on Neural Networks* 10(3) (1999), 626–634, Section III.B, Equations (14)–(16), and Section IV.B, Equations (17)–(20), [doi:10.1109/72.761722](https://doi.org/10.1109/72.761722).
- A. Hyvärinen and E. Oja, "A fast fixed-point algorithm for independent component analysis", *Neural Computation* 9(7) (1997), 1483–1492, [doi:10.1162/neco.1997.9.7.1483](https://doi.org/10.1162/neco.1997.9.7.1483).
