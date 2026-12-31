# Gaussian correction for the spherical cavity Gibbs measure

Fix a positive integer $M$ and a mixture $\xi(x)=\sum_{p\ge 1}\beta_p^2x^p$ with $\beta_p\ge 0$ and $\sum_{p\ge 1}2^p\beta_p^2<\infty$. Use the [spherical Hamiltonians and cavity fields](spherical-cavity-fields.md) on the sphere $S_N$ of radius $\sqrt N$, with normalized surface measure $\lambda_N$. Write $Z_N$ for the partition function of $H_N$ and $\langle\cdot\rangle_{M,N}$ for the Gibbs average of $H_{M,N}$.

Let $y$ be the independent centered Gaussian field with covariance $R\xi'(R)-\xi(R)$ at $\sigma,\tau\in S_N$, where $R=\sigma\cdot\tau/N$. Take expectations over the couplings and the field.

**Chen, Lemma 2.3, (2.12).**

$$
\lim_{N\to\infty}\left(
\mathbb E\log\frac{Z_N}{\int_{S_N}e^{H_{M,N}(\sigma)}\,d\lambda_N(\sigma)}
-\mathbb E\log\left\langle e^{\sqrt M\,y(\sigma)}\right\rangle_{M,N}
\right)=0.
$$

## Depends on

- [Gibbs measure and cavity fields for the spherical mixed p-spin model](spherical-cavity-fields.md): the two normalizations of the Hamiltonian and the field $y$.

## Proof depends on

- [Gaussian integration by parts and spin-glass interpolation derivative](../interpolation-and-cavity-methods/gaussian-integration-by-parts-and-sk-interpolation.md): the finite configuration formula.
- [Regression calibration is exact for a log-linear risk](../../../Probability/linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/measurement-error-in-logistic-regression/integral-exp-affine-gaussian-real.md): the exponential moment of a normal variable.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Almost sure convergence of averages under pairwise independence](../../../Probability/laws-of-large-numbers/the-strong-law-for-pairwise-independent-identica/almost-sure-convergence-of-averages-under-pairwi.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, Lemma 2.3, (2.12).
