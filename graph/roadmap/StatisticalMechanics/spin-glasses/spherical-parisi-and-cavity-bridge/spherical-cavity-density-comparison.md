# Gaussian density comparison on the cavity shell

Fix a positive integer $M$, a real $\delta>0$ and a spherical mixed $p$-spin model with $\beta_p\ge 0$ and $\sum_{p\ge 1}2^p\beta_p^2<\infty$. Write $J_{M,N}$ for its [cavity partition integral](spherical-cavity-partition-bound.md) at a given $\varepsilon\in\mathbb R^M$, and $F_{M,N}$ for the [slicing density](spherical-cavity-coordinate-slicing.md). Let

$$
A_\delta=\{\varepsilon\in\mathbb R^M:M\le\|\varepsilon\|^2\le M(1+\delta)\},\qquad
F_M(\varepsilon)=(2\pi)^{-M/2}e^{-\|\varepsilon\|^2/2}.
$$

**Chen, Lemma 2.6, (2.16).** With expectation over the Gaussian couplings and cavity fields,

$$
\liminf_{N\to\infty}\mathbb E\log
\frac{\int_{A_\delta}F_{M,N}(\varepsilon)J_{M,N}(\varepsilon)\,d\varepsilon}
{\int_{A_\delta}F_M(\varepsilon)J_{M,N}(\varepsilon)\,d\varepsilon}
\ \ge\ 0.
$$

The ratio is taken for $N$ large enough that $N+1>M(1+\delta)$.

## Depends on

- [Slicing spherical measure into cavity coordinates](spherical-cavity-coordinate-slicing.md): $F_{M,N}$ and its normalization.
- [Lower bound for the spherical cavity partition integral](spherical-cavity-partition-bound.md): the definition of $J_{M,N}$.

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): convergence of the normalizing integrals.
- [Evaluation of the Gaussian integral on the real line](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/one-dimensional-gaussian-integrals/evaluation-of-the-gaussian-integral-on-the-real.md): the limit of the normalizing integrals.
- [Linear lower bound for the exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): the Gaussian domination of the one-dimensional factors.

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, Lemma 2.6, (2.16).
