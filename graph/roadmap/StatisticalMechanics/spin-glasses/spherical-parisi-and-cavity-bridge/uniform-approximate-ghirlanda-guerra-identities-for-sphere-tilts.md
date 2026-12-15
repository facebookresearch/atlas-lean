# Uniform approximate Ghirlanda–Guerra identities for Gaussian sphere tilts

A generic Gaussian tilt of an arbitrary probability measure on a Euclidean unit sphere satisfies the Ghirlanda–Guerra identities up to an error that vanishes with the tilt strength, uniformly in the dimension and the original measure.

Let $N\ge1$, let $S^{N-1}=\{z\in\mathbb R^N:\|z\|_2=1\}$, and let $\nu$ be a probability measure on $S^{N-1}$. For every integer $p\ge1$, let

$$
g_p(z)=\sum_{1\le i_1,\ldots,i_p\le N}g_{i_1,\ldots,i_p}z_{i_1}\cdots z_{i_p},
$$

where all coefficients are independent standard Gaussians, independently over $p$. Let $(x_p)_{p\ge1}$ be independent uniform random variables on $[0,1]$, independent of the Gaussian coefficients. For $v\ge1$, set

$$
g_v(z)=v\sum_{p\ge1}2^{-p}x_pg_p(z),
\qquad
d\nu_{g_v}(z)=\frac{e^{g_v(z)}\,d\nu(z)}{\int e^{g_v(w)}\,d\nu(w)}.
$$

Write $\langle\cdot\rangle$ for expectation over independent replicas $z^1,z^2,\ldots$ from $\nu_{g_v}$, and write $\mathbb E_g$ and $\mathbb E_x$ for the Gaussian and uniform-random-variable expectations.

**Theorem (Panchenko, 2007, Theorem 2).** For every $n\ge2$, every measurable $f:(S^{N-1})^n\to[-1,1]$, and every continuous $\psi:[-1,1]\to\mathbb R$, there is an error $\delta(\psi,n,v)$, independent of $N$ and $\nu$, such that $\delta(\psi,n,v)\to0$ as $v\to\infty$ and

$$
\begin{aligned}
\mathbb E_x\Bigg|\,&\mathbb E_g\big\langle f\,\psi(z^1\!\cdot z^{n+1})\big\rangle
-\frac1n\mathbb E_g\langle f\rangle\,\mathbb E_g\big\langle\psi(z^1\!\cdot z^2)\big\rangle\\
&-\frac1n\sum_{\ell=2}^n\mathbb E_g\big\langle f\,\psi(z^1\!\cdot z^\ell)\big\rangle\Bigg|
\le \delta(\psi,n,v).
\end{aligned}
$$

## Depends on

- [Ghirlanda–Guerra overlap identities](../interpolation-and-cavity-methods/ghirlanda-guerra-identities.md): the exact limiting identity approximated here

## Proof depends on

- [Gaussian integration by parts and spin-glass interpolation derivative](../interpolation-and-cavity-methods/gaussian-integration-by-parts-and-sk-interpolation.md): Gaussian integration by parts for each $p$-spin process $g_p$
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): dimension-free concentration of the tilted log-partition function

## Sources

- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, equation (1.1), Theorem 2, and Lemma 1, [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).
