# Hüsler–Reiss multivariate Pareto distribution

The Hüsler–Reiss multivariate Pareto distribution is a Gaussian-like parametric family of multivariate Pareto laws, indexed by a strictly conditionally negative definite variogram matrix $\Gamma$ whose conditioned log-ratios are multivariate Gaussian.

Let $d \ge 2$ and $V = \{1, \dots, d\}$. A symmetric matrix $\Gamma = (\Gamma_{ij})_{i,j \in V} \in [0, \infty)^{d \times d}$ is a **strictly conditionally negative definite variogram matrix** if $\Gamma_{ii} = 0$ for all $i \in V$, $\Gamma_{ij} > 0$ for all $i \ne j$, and $v^\top \Gamma v < 0$ for every nonzero $v \in \mathbb{R}^d$ satisfying $\sum_{i=1}^d v_i = 0$. For each reference index $k \in V$, the $(d - 1) \times (d - 1)$ matrix $\Sigma^{(k)}$ indexed by $V \setminus \{k\}$ with entries

$$
\Sigma^{(k)}_{ij} = \frac{1}{2}\bigl(\Gamma_{ik} + \Gamma_{jk} - \Gamma_{ij}\bigr), \qquad i, j \in V \setminus \{k\},
$$

is symmetric and strictly positive definite.

The **Hüsler–Reiss multivariate Pareto distribution** with parameter $\Gamma$ is the multivariate Pareto distribution on $\mathcal{L} = \{y \in [0, \infty)^d : \|y\|_\infty > 1\}$ whose exponent measure $\Lambda$ has strictly positive Lebesgue density $\lambda : (0, \infty)^d \to (0, \infty)$ given, for any choice of $k \in V$, by

$$
\lambda(y) = y_k^{-2} \left(\prod_{i \in V \setminus \{k\}} y_i^{-1}\right) \varphi_{d-1}\!\left(\log\!\left(\frac{y_{V \setminus \{k\}}}{y_k}\right) + \frac{1}{2}\Gamma_{V \setminus \{k\}, k};\, \Sigma^{(k)}\right),
$$

where $\varphi_{d-1}(\cdot; \Sigma^{(k)})$ is the centered $(d - 1)$-dimensional Gaussian density with covariance $\Sigma^{(k)}$ (whose determinant is strictly positive). The expression for $\lambda(y)$ is independent of $k$, and for every $k \in V$ the single-exceedance vector $Y^{(k)} = (Y \mid Y_k > 1)$ satisfies

$$
\log\!\left(\frac{Y^{(k)}_{V \setminus \{k\}}}{Y^{(k)}_k}\right) \sim \mathcal{N}_{d-1}\!\left(-\frac{1}{2}\Gamma_{V \setminus \{k\}, k},\, \Sigma^{(k)}\right) \qquad \text{independently of } Y^{(k)}_k \sim \mathrm{Pareto}(1).
$$

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)

## Proof depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)

## Sources

- J. Hüsler and R.-D. Reiss, *Maxima of normal random vectors: between independence and complete dependence*, Statistics & Probability Letters 7 (1989), 283–286, [DOI:10.1016/0167-7152(89)90106-5](https://doi.org/10.1016/0167-7152(89)90106-5), Theorem 2.1.
- S. Engelke, A. Malinowski, Z. Kabluchko, and M. Schlather, *Estimation of Hüsler–Reiss distributions and Brown–Resnick processes*, Journal of the Royal Statistical Society Series B 77 (2015), 239–265, [DOI:10.1111/rssb.12074](https://doi.org/10.1111/rssb.12074), Section 2.
- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355), Section 2.2 (Example 2) and Section 4.3 (Eqs. 25–28).
