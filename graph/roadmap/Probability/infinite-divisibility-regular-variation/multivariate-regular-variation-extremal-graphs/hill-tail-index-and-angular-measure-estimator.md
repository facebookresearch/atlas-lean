# Hill tail-index estimator and empirical angular measure

From i.i.d. observations in $\mathbb{R}^d$ with radial norms ordered from largest to smallest, the Hill estimator estimates the reciprocal tail index $\gamma = 1/\alpha$ and the thresholded empirical measure estimates the angular measure $H$ on $\mathbb{S}^{d-1}$.

Let $X_1, \dots, X_n$ ($n \ge 2$) be i.i.d. random vectors in $\mathbb{R}^d$ ($d \ge 1$) with radial norms $R_i = \|X_i\|$ for a fixed norm $\|\cdot\|$ on $\mathbb{R}^d$, and let $R_{(1)} \ge R_{(2)} \ge \dots \ge R_{(n)} \ge 0$ denote the decreasing order statistics of $R_1, \dots, R_n$. Fix an integer exceedance count $k \in \{1, \dots, n - 1\}$ (in asymptotic analysis, an intermediate sequence $k = k_n$ with $k_n \to \infty$ and $k_n / n \to 0$).

On the event $\{R_{(k+1)} > 0\}$ (which holds almost surely for all sufficiently large $n$ whenever $X$ is multivariate regularly varying with index $\alpha > 0$), the **Hill estimator** of the extreme-value index $\gamma = 1/\alpha > 0$ is

$$
\hat{\gamma}_{n, k} = \frac{1}{k} \sum_{i=1}^k \log\!\left(\frac{R_{(i)}}{R_{(k+1)}}\right),
$$

with tail-index estimate $\hat{\alpha}_{n, k} = 1 / \hat{\gamma}_{n, k}$ (the reciprocal of $\hat{\gamma}_{n, k}$) when $\hat{\gamma}_{n, k} > 0$. The **empirical angular (spectral) measure** $\hat{H}_{n, k}$ on the unit sphere $\mathbb{S}^{d-1} = \{s \in \mathbb{R}^d : \|s\| = 1\}$ is the random probability measure defined for Borel sets $B \subseteq \mathbb{S}^{d-1}$ by

$$
\hat{H}_{n, k}(B) = \frac{1}{k} \sum_{i=1}^n \mathbf{1}\!\left\{R_i > R_{(k+1)},\; \frac{X_i}{R_i} \in B\right\}
$$

(with ties at $R_{(k+1)}$ occurring with probability $0$ when the radial distribution is continuous).

## Depends on

- [Polar-coordinate and angular measure characterization of multivariate regular variation](spectral-and-angular-measure-characterization.md)
- [Regularly varying function](../regular-variation/is-regularly-varying.md)

## Proof depends on

- [Polar-coordinate and angular measure characterization of multivariate regular variation](spectral-and-angular-measure-characterization.md)

## Sources

- B. M. Hill, *A simple general approach to inference about the tail of a distribution*, Annals of Statistics 3 (1975), 1163–1174, [DOI:10.1214/aos/1176343247](https://doi.org/10.1214/aos/1176343247), Section 2.
- S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer (2007), [DOI:10.1007/978-0-387-45024-7](https://doi.org/10.1007/978-0-387-45024-7), Chapter 4 (Section 4.4) and Chapter 9 (Section 9.2).
- L. de Haan and A. Ferreira, *Extreme Value Theory: An Introduction*, Springer (2006), [DOI:10.1007/0-387-34471-3](https://doi.org/10.1007/0-387-34471-3), Chapter 3 (Section 3.2) and Chapter 7 (Section 7.2).
