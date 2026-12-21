# Gaussian location convolution kernel dominance

For real Gaussian location experiments $\mathcal{E}_1 = \{N(\theta, \sigma_1^2)\}$ and $\mathcal{E}_2 = \{N(\theta, \sigma_2^2)\}$ with $0 < \sigma_1 \le \sigma_2$, the additive noise kernel $K(x, dy) = N(x, \sigma_2^2 - \sigma_1^2)(dy)$ satisfies $K N(\theta, \sigma_1^2) = N(\theta, \sigma_2^2)$, proving $\delta(\mathcal{E}_1, \mathcal{E}_2) = 0$.

Let $0 < \sigma_1 \le \sigma_2$ and define the two Gaussian location experiments on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$ indexed by $\Theta = \mathbb{R}$:

$$
\mathcal{E}_1 = \bigl(\mathbb{R}, \mathcal{B}(\mathbb{R}), \{N(\theta, \sigma_1^2) : \theta \in \mathbb{R}\}\bigr), \qquad \mathcal{E}_2 = \bigl(\mathbb{R}, \mathcal{B}(\mathbb{R}), \{N(\theta, \sigma_2^2) : \theta \in \mathbb{R}\}\bigr).
$$

Let $\tau^2 = \sigma_2^2 - \sigma_1^2 \ge 0$, and define the additive-noise Markov kernel $K : \mathbb{R} \times \mathcal{B}(\mathbb{R}) \to [0, 1]$ by

$$
K(x, dy) = N(x, \sigma_2^2 - \sigma_1^2)(dy) \qquad (x \in \mathbb{R}),
$$

with the degenerate convention $N(x, 0) = \delta_x$ when $\sigma_1 = \sigma_2$. Then:

1. For every $\theta \in \mathbb{R}$, the pushforward measure $K N(\theta, \sigma_1^2)$ equals the convolution $N(\theta, \sigma_1^2) * N(0, \sigma_2^2 - \sigma_1^2) = N(\theta, \sigma_2^2)$.
2. Consequently, the one-sided Le Cam deficiency vanishes identically: $\delta(\mathcal{E}_1, \mathcal{E}_2) = 0$, and $\mathcal{E}_1 \succeq \mathcal{E}_2$ in Blackwell's order.

## Proof sketch

The kernel $K$ is the additive-noise kernel with map $f(x) = x$ and noise law $\nu = N(0, \tau^2)$, so for $X \sim N(\theta, \sigma_1^2)$ and independent $Z \sim N(0, \tau^2)$, the composed measure $K N(\theta, \sigma_1^2)$ is the law of $X + Z$, namely the convolution $N(\theta, \sigma_1^2) * N(0, \tau^2)$. By additivity of means and variances under Gaussian convolution (verified via characteristic functions $\exp(i t \theta - \frac{1}{2}\sigma_1^2 t^2)\exp(-\frac{1}{2}(\sigma_2^2 - \sigma_1^2) t^2) = \exp(i t \theta - \frac{1}{2}\sigma_2^2 t^2)$), $K N(\theta, \sigma_1^2) = N(\theta, \sigma_2^2)$ for every $\theta \in \mathbb{R}$. Hence $\|K N(\theta, \sigma_1^2) - N(\theta, \sigma_2^2)\|_1 = 0$ uniformly in $\theta \in \mathbb{R}$, giving $\delta(\mathcal{E}_1, \mathcal{E}_2) = 0$ and $\mathcal{E}_1 \succeq \mathcal{E}_2$.

## Depends on

- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)
- [One-sided Le Cam deficiency](../le-cam-deficiency-and-torgersen-comparison/le-cam-deficiency.md)
- [The additive-noise kernel](../../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/noise-kernel.md)

## Proof depends on

- [One-sided Le Cam deficiency](../le-cam-deficiency-and-torgersen-comparison/le-cam-deficiency.md)
- [Le Cam's randomization criterion for epsilon-deficiency](../le-cam-deficiency-and-torgersen-comparison/le-cam-randomization-criterion.md)
- [The additive-noise kernel](../../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/noise-kernel.md)

## Sources

- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 7.5 and Example 7.5.1, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- L. Le Cam and G. L. Yang, *Asymptotics in Statistics: Some Basic Concepts*, 2nd ed., Springer, 2000, Chapter 1, Section 1.2, [DOI:10.1007/978-1-4612-1166-2](https://doi.org/10.1007/978-1-4612-1166-2).
