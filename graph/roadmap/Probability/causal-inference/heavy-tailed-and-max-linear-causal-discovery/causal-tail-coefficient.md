# Causal tail coefficient and its rank-based estimator

The causal tail coefficient $\Gamma_{X \to Y}$ is the limiting conditional expectation of the transformed target rank $F_Y(Y)$ given that $F_X(X)$ exceeds a quantile $u \to 1^-$, measuring directional extreme-value dependence.

Let $X$ and $Y$ be real-valued random variables with continuous marginal cumulative distribution functions $F_X$ and $F_Y$, so that $F_X(X)$ and $F_Y(Y)$ are uniformly distributed on $(0, 1)$ and $\mathbb{P}(F_X(X) > u) = 1 - u > 0$ for every $u \in (0, 1)$. The page assumes continuous margins; Gnecco et al. (Definition 1) define $\Gamma$ for any two random variables $X$ and $Y$, whenever the limit exists. The **(upper) causal tail coefficient** from $X$ to $Y$ is defined as

$$
\Gamma_{X \to Y} = \lim_{u \to 1^-} \mathbb{E}\bigl[F_Y(Y) \mid F_X(X) > u\bigr] \in [0, 1],
$$

whenever this limit exists. It is invariant under strictly increasing marginal transformations, equals $1/2$ when $X$ and $Y$ are independent, and is generally asymmetric ($\Gamma_{X \to Y} \ne \Gamma_{Y \to X}$).

To accommodate real-valued (possibly negative) effects and both tails, the **two-sided causal tail coefficient** uses $\sigma(t) = |2t - 1|$ on $[0, 1]$ and is defined by

$$
\Psi_{X \to Y} = \lim_{u \to 1^-} \mathbb{E}\bigl[\sigma(F_Y(Y)) \mid \sigma(F_X(X)) > u\bigr] \in [0, 1],
$$

whenever this limit exists.

Given i.i.d. observations $(X_1, Y_1), \dots, (X_n, Y_n)$ ($n \ge 2$) and an integer exceedance count $1 \le k < n$, the **nonparametric rank estimator** of $\Gamma_{X \to Y}$ is

$$
\hat{\Gamma}_{X \to Y}^{(n, k)} = \frac{1}{k} \sum_{i=1}^n \hat{F}_Y(Y_i)\, \mathbf{1}\!\left\{X_i > X_{(n - k)}\right\}, \qquad \hat{F}_Y(y) = \frac{1}{n} \sum_{m=1}^n \mathbf{1}\{Y_m \le y\},
$$

where $X_{(1)} \le \dots \le X_{(n)}$ are the order statistics of $X_1, \dots, X_n$ (with continuous margins ensuring almost surely no ties).

## Depends on

- [Probability integral transform](../../distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Upper tail dependence coefficient and extremal correlation](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/tail-dependence-coefficient-and-extremal-correlation.md)

## Proof depends on

- [Probability integral transform](../../distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Annals of Statistics 49 (2021), 1755–1778, [DOI:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), Section 2 (Definition 1, Eq. 3), Section 2.3 (Eq. 8), Section 4.1 (Eq. 10), and Section 4.3.
