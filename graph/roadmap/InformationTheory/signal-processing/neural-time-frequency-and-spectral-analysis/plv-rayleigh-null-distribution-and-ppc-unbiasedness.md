# Finite-sample bias of PLV, unbiasedness of PPC, and Rayleigh null law

For independent identically distributed trial phases, squared PLV carries a nonnegative sample-size bias $(1 - \rho^2)/N$ (strictly positive whenever $\rho < 1$) that PPC eliminates completely, while under the uniform circular null $N\,\operatorname{PLV}^2$ converges to an exponential law (the Rayleigh test limit).

**Theorem.** Let $\Delta\phi_1, \dots, \Delta\phi_N$ ($N \ge 2$) be i.i.d. random angles on $(-\pi, \pi]$ with population mean resultant length $\rho = \bigl|\mathbb{E}[e^{i\Delta\phi_1}]\bigr| \in [0, 1]$. Then:

1. **Exact squared-PLV bias and PPC unbiasedness:**

$$
\mathbb{E}\bigl[\operatorname{PLV}^2\bigr] = \rho^2 + \frac{1 - \rho^2}{N}, \qquad \mathbb{E}[\operatorname{PPC}] = \rho^2.
$$

2. **Asymptotic Rayleigh null distribution:** Under the uniform null $\Delta\phi_n \stackrel{\text{i.i.d.}}{\sim} \operatorname{Uniform}(-\pi, \pi)$, the Rayleigh statistic $Z_N = N\,\operatorname{PLV}^2$ satisfies

$$
2 Z_N = 2 N\,\operatorname{PLV}^2 \xrightarrow{d} \chi^2_2 \qquad (N \to \infty),
$$

so $\lim_{N \to \infty} \mathbb{P}(N\,\operatorname{PLV}^2 \ge z) = e^{-z}$ for every $z \ge 0$.

## Depends on

- [Phase-locking value (PLV) and debiased pairwise phase consistency (PPC)](phase-locking-value.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Phase-locking value (PLV) and debiased pairwise phase consistency (PPC)](phase-locking-value.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [Multivariate central limit theorem](../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley, 2000, Sections 4.8 and 6.3.1, [doi:10.1002/9780470316979](https://doi.org/10.1002/9780470316979).
- M. Vinck, M. van Wingerden, T. Womelsdorf, P. Fries and C. M. A. Pennartz, "The pairwise phase consistency: A bias-free measure of rhythmic neuronal synchronization", *NeuroImage* 51(1) (2010), 112–122, Appendix A, [doi:10.1016/j.neuroimage.2010.01.073](https://doi.org/10.1016/j.neuroimage.2010.01.073).
