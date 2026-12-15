# Uniform approximate Ghirlanda–Guerra identities for Gaussian sphere tilts

A generic Gaussian tilt of an arbitrary probability measure on a Euclidean unit sphere satisfies the Ghirlanda–Guerra identities up to an error that vanishes with the tilt strength, uniformly in the dimension and the original measure.

Use the Gaussian processes $g_p$, random tilt $g_v$, tilted measure $\nu_{g_v}$, replica expectation $\langle\cdot\rangle$, and outer expectations $\mathbb E_g$ and $\mathbb E_x$ from [Generic Gaussian tilt of a sphere measure](generic-gaussian-tilt-of-sphere-measures.md).

**Theorem (Panchenko, 2007, Theorem 2).** For every $n\ge2$, every measurable $f:(S^{N-1})^n\to[-1,1]$, and every continuous $\psi:[-1,1]\to\mathbb R$, there is an error $\delta(\psi,n,v)$, independent of $N$ and $\nu$, such that $\delta(\psi,n,v)\to0$ as $v\to\infty$ and

$$
\begin{aligned}
\mathbb E_x\Bigg|\,&\mathbb E_g\big\langle f\,\psi(z^1\!\cdot z^{n+1})\big\rangle
-\frac1n\mathbb E_g\langle f\rangle\,\mathbb E_g\big\langle\psi(z^1\!\cdot z^2)\big\rangle\\
&-\frac1n\sum_{\ell=2}^n\mathbb E_g\big\langle f\,\psi(z^1\!\cdot z^\ell)\big\rangle\Bigg|
\le \delta(\psi,n,v).
\end{aligned}
$$

## Proof

Gaussian integration by parts reduces the identity first to monomials $\psi(q)=q^p$. The uniform self-averaging estimate controls the resulting covariance with $g_p$ and makes the error vanish as $v\to\infty$. Uniform polynomial approximation on $[-1,1]$ then extends the identity from monomials to every continuous $\psi$.

## Depends on

- [Generic Gaussian tilt of a sphere measure](generic-gaussian-tilt-of-sphere-measures.md): the Gaussian processes and tilted replica measure

## Proof depends on

- [Uniform self-averaging for Gaussian sphere tilts](uniform-self-averaging-for-gaussian-sphere-tilts.md): the dimension- and measure-uniform covariance error estimate
- [Gaussian integration by parts and spin-glass interpolation derivative](../interpolation-and-cavity-methods/gaussian-integration-by-parts-and-sk-interpolation.md): Gaussian integration by parts for each $p$-spin process $g_p$
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): uniform polynomial approximation of continuous functions on $[-1,1]$

## Background

- [Ghirlanda–Guerra overlap identities](../interpolation-and-cavity-methods/ghirlanda-guerra-identities.md): the exact limiting identity approximated here

## Sources

- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, Theorem 2 and proof, [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).
