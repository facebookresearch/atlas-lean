# Planar Wick data and convergence of periodic approximations

Let $\xi$ be an isonormal Gaussian process on real $L^2(\mathbb R_+\times\mathbb R^2,dr\,dz)$, the restriction of unit-intensity white noise to nonnegative times, and let $G_t$ be the Gaussian heat kernel for $\Delta$. Use the [inhomogeneous dyadic blocks](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md), and write $B^{s,\sigma}_{r,q}$ for the completion of compactly supported smooth functions in the dyadic $B^s_{r,q}$ norm using the spatial measure $(1+|z|^2)^{-\sigma/2}\,dz$. Use the $L^r$ norm for this spatial measure and the $\ell^q$ norm for the sequence of weighted dyadic blocks. For each smooth compactly supported real test function $\varphi$ let

$$
U(t)(\varphi)=\xi\bigl((r,z)\mapsto \mathbf 1_{(0,t]}(r)\,(G_{t-r}*\varphi)(z)\bigr).
$$

This is the zero-start heat convolution in the sense of (5.17); the endpoint $r=t$ does not affect the $L^2$ integrand. Write $U^{:2:},U^{:3:}$ for the second and third Wick powers with respect to this time-dependent covariance, defined by the multiple stochastic integrals in (5.18). Products with the smooth heat part use the weighted Besov multiplication of §3.3 and §4.1. Let $V(t)=G_t*X_0$ and put $c(t)=\int_t^1\int_{\mathbb R^2}G_r(z)^2\,dz\,dr=\log(1/t)/(8\pi)$ for $t>0$. Then the enhancement of the heat solution from $X_0$, in the subtraction convention of (5.42), is

$$
\begin{aligned}
Z^{[1]}&=U+V,\\
Z^{[2]}&=U^{:2:}-c(t)+2UV+V^2,\\
Z^{[3]}&=U^{:3:}-3c(t)U+3(U^{:2:}-c(t))V+3UV^2+V^3.
\end{aligned}
$$

For $0<\alpha\le1$, $T>0$, $\sigma>2$, $p\ge3$ and $X_0\in B^{-\alpha,\sigma}_{p,\infty}$, use the periodic approximations $Z_M^{[n]}$ of (5.42) for $M\ge1$: the noise on the centered period square of side $M$ is repeated with period $M$ in each spatial direction; the initial datum is cut off and periodized as in Lemma 13; use $G^M_r(z)=\sum_{y\in M\mathbb Z^2}G_r(z+y)$ and variance correction $c_M(t)=\int_t^1\int_{[-M/2,M/2)^2}(G_r^M(z))^2\,dz\,dr$. Let $p_n=p/n$. For each $\widetilde\alpha>\alpha$ and $\widetilde\sigma>\sigma$, with probability one there exists a sequence $M_k\to\infty$ such that for all $n=1,2,3$,

$$
\begin{aligned}
\sup_k\,\sup_{0<t\le T} t^{(n-1)\widetilde\alpha}\|Z_{M_k}^{[n]}(t)\|_{B^{-\alpha,\sigma}_{p_n,\infty}}&<\infty,\\
\lim_{k\to\infty}\sup_{0<t\le T}t^{(n-1)\widetilde\alpha}\|Z_{M_k}^{[n]}(t)-Z^{[n]}(t)\|_{B^{-\widetilde\alpha,\widetilde\sigma}_{p_n,\infty}}&=0.
\end{aligned}
$$

The finite correction uses time $1$ as subtraction reference. It differs from renormalizing anew with the variance at every observation time.

## Depends on

- [Gaussian heat kernel](../../../../Analysis/partial-differential-equations/heat-equation/heat-kernel.md) (underlying planar kernel)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md) (dyadic blocks)
- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](wiener-chaos-and-wick-powers-of-gaussian-fields.md) (Gaussian Wick convention)

## Proof depends on

- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](wiener-chaos-and-wick-powers-of-gaussian-fields.md)

## Expansion

Record the periodized iterated heat kernels and the covariance and time-increment estimates of Theorem 5.1, the initial-condition approximation of Lemma 13, and the weighted multiplication and smoothing estimates used in Corollary 4. Keep the stronger weighted bound distinct from convergence in the weaker spatial weight and regularity norm.

## Sources

- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, [journal version](https://doi.org/10.1214/16-AOP1116), §3.3, Corollaries 1–2, pp. 2417–2418, with §4.1/(4.1)–(4.3), p. 2426 (weighted multiplication and norm); Definition 4 and (5.2)–(5.4), pp. 2427–2428; (5.16)–(5.18) and Theorem 5.1, pp. 2431–2433; Lemma 13, pp. 2439–2441; (5.41)–(5.42) and Remark 20, pp. 2441–2442; Corollary 4 and its proof, pp. 2443–2444.
