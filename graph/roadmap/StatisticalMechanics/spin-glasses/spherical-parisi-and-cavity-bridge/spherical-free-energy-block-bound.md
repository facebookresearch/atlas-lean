# Fixed-block lower bound for the spherical free energy

Let $Z_N$ be the [spherical mixed $p$-spin partition function](spherical-cavity-fields.md) for a fixed sequence $\beta_p\ge 0$ with $\sum_{p\ge 1}2^p\beta_p^2<\infty$. The expectation $\mathbb E$ is over the Gaussian couplings.

**Chen, §2, (2.8).** For each fixed positive integer $M$,

$$
\liminf_{N\to\infty}\frac{1}{N}\mathbb E\log Z_N
\ \ge\ \frac{1}{M}\liminf_{N\to\infty}\mathbb E\log\frac{Z_{N+M}}{Z_N}.
$$

## Depends on

- [Gibbs measure and cavity fields for the spherical mixed p-spin model](spherical-cavity-fields.md): $Z_N$ and $Z_{N+M}$.

## Proof depends on

- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): a lower bound on $\log Z_N$.

## Expansion

The analytic prerequisite is integrability of $\log Z_N$ for each positive integer $N$.

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, (2.8).
