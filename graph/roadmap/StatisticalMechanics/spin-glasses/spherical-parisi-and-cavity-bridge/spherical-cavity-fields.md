# Gibbs measure and cavity fields for the spherical mixed p-spin model

Let $M,N$ be positive integers. For each positive integer $n$, let $\lambda_n$ be normalized surface measure on $S_n=\{\sigma\in\mathbb R^n:\|\sigma\|=\sqrt n\}$, with equal masses at $-1$ and $1$ when $n=1$. Take $\beta_p\ge 0$ with $\sum_{p\ge 1}2^p\beta_p^2<\infty$ and write

$$
\xi(x)=\sum_{p\ge 1}\beta_p^2 x^p,\qquad \theta(x)=x\xi'(x)-\xi(x)\qquad (-1\le x\le 1).
$$

For independent standard normal variables $g_{i_1,\ldots,i_p}$ indexed by ordered tuples of all positive lengths, put

$$
H_{M,N}(\sigma)=\sum_{p\ge 1}\frac{\beta_p}{(M+N)^{(p-1)/2}}
\sum_{1\le i_1,\ldots,i_p\le N}g_{i_1,\ldots,i_p}\sigma_{i_1}\cdots\sigma_{i_p},\qquad \sigma\in S_N.
$$

The spherical Hamiltonian $H_N$ uses the same formula with $N$ in place of $M+N$. Its partition function is $Z_N=\int_{S_N}e^{H_N}\,d\lambda_N$. The cavity Gibbs measure $G_{M,N}$ and its average of an integrable function $f$ are

$$
G_{M,N}(d\sigma)=\frac{e^{H_{M,N}(\sigma)}\,d\lambda_N(\sigma)}{\int_{S_N}e^{H_{M,N}}\,d\lambda_N},\qquad
\langle f\rangle_{M,N}=\int_{S_N}f\,dG_{M,N}.
$$

The cavity fields $z=(z_1,\ldots,z_M)$ and $y$ on $S_N$ are independent centered Gaussian processes, independent of the couplings $g$. For $\sigma,\tau\in S_N$, write $R=\sigma\cdot\tau/N$. Use jointly measurable versions of the random fields in integrals. The covariances of $z$ and $y$ are

$$
\mathbb E[z_i(\sigma)z_j(\tau)]=\mathbf 1_{\{i=j\}}\xi'(R)\quad (1\le i,j\le M),\qquad
\mathbb E[y(\sigma)y(\tau)]=\theta(R).
$$

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): joint measurability in the randomness and the spin configuration.
- [Multivariate normal distribution](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md): the Gaussian laws of finite collections of field values.
- [Surface measure of the unit sphere as a cone measure](../../../MeasureTheory/haar-measure/surface-measure-of-the-unit-sphere-as-a-cone-measure.md): surface measure in dimensions $n\ge 2$.

## Proof depends on

None: these are definitions.

## Expansion

The separate objects are the spherical Hamiltonian and partition function, the cavity Gibbs measure, and the Gaussian fields with covariances $\xi'$ and $\theta$.

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §1 (the model (1.1)–(1.2)) and §2, (2.1)–(2.3).
