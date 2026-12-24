# Lower bound for the spherical cavity partition integral

Fix an integer $M\ge 1$, a real $\delta>0$ and a mixture $\xi(x)=\sum_{p\ge 1}\beta_p^2x^p$ with $\beta_p\ge 0$ and $\sum_{p\ge 1}2^p\beta_p^2<\infty$. Use the [spherical mixed $p$-spin model](spherical-cavity-fields.md) with partition function $Z_{M+N}$ on $S_{M+N}$ and cavity Hamiltonian $H_{M,N}$ on $S_N$. Let $z$ consist of $M$ independent centered Gaussian fields on $S_N$, independent of the couplings, each with covariance $\xi'(\sigma\cdot\tau/N)$ at $\sigma,\tau\in S_N$.

For $\varepsilon\in\mathbb R^M$ put

$$
J_{M,N}(\varepsilon)=\int_{S_N}\exp\bigl(H_{M,N}(\sigma)+\varepsilon\cdot z(\sigma)\bigr)\,d\lambda_N(\sigma),
$$

where $\lambda_N$ is normalized surface measure. Let $F_{M,N}$ be the [slicing density](spherical-cavity-coordinate-slicing.md) and $A_\delta=\{\varepsilon\in\mathbb R^M:M\le\|\varepsilon\|^2\le M(1+\delta)\}$. The expectation is over all Gaussian randomness.

**Chen, Lemma 2.5, (2.15).**

$$
\liminf_{N\to\infty}\mathbb E\log
\frac{Z_{M+N}}{\int_{A_\delta}F_{M,N}(\varepsilon)J_{M,N}(\varepsilon)\,d\varepsilon}
\ \ge\ -M\delta\xi'(1).
$$

The ratio is taken for $N$ large enough that $N+1>M(1+\delta)$.

## Depends on

- [Gibbs measure and cavity fields for the spherical mixed p-spin model](spherical-cavity-fields.md): $H_{M,N}$, $Z_{M+N}$ and $z$.
- [Slicing spherical measure into cavity coordinates](spherical-cavity-coordinate-slicing.md): the density $F_{M,N}$.

## Proof depends on

- [Slicing spherical measure into cavity coordinates](spherical-cavity-coordinate-slicing.md): the integral identity for $\lambda_{M+N}$.
- [Gaussian integration by parts and spin-glass interpolation derivative](../interpolation-and-cavity-methods/gaussian-integration-by-parts-and-sk-interpolation.md): the finite configuration formula.

## Expansion

The comparison needs Gaussian interpolation on $S_N\times A_\delta$ and covariance estimates for the Hamiltonian in cavity coordinates.

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, Lemma 2.5, (2.15).
