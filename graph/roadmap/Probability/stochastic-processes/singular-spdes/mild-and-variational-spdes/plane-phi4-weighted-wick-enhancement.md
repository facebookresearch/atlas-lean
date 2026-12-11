# Planar Wick data and convergence of periodic approximations

Let $\xi$ be real space-time white noise of unit intensity on $\mathbb R_+\times\mathbb R^2$ and let $G_t$ be the heat kernel for $\Delta$. Use the [inhomogeneous dyadic blocks](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md), and write $B^{s,\sigma}_{r,q}$ for the completion of compactly supported smooth functions in the dyadic $B^s_{r,q}$ norm using the spatial measure $(1+|z|^2)^{-\sigma/2}\,dz$. Write $U(t)=\int_0^t G_{t-r}*\xi(dr)$ for the additive heat convolution started at zero, with $U^{:2:},U^{:3:}$ its Wick powers relative to its own time-dependent covariance. Let $V(t)=G_t*X_0$ and put $c(t)=\int_t^1\int_{\mathbb R^2}G_r(z)^2\,dz\,dr=\log(1/t)/(8\pi)$ for $t>0$. Then the enhancement of the heat solution from $X_0$, in the subtraction convention of (5.42), is

$$
\begin{aligned}
Z^{[1]}&=U+V,\\
Z^{[2]}&=U^{:2:}-c(t)+2UV+V^2,\\
Z^{[3]}&=U^{:3:}-3c(t)U+3(U^{:2:}-c(t))V+3UV^2+V^3.
\end{aligned}
$$

For $0<\alpha\le1$, $T>0$, $\sigma>2$, $p\ge3$ and $X_0\in B^{-\alpha,\sigma}_{p,\infty}$, use the periodic approximations $Z_M^{[n]}$ of (5.42): the noise on the centered period square of side $M$ is repeated with period $M$ in each spatial direction; the initial datum is cut off and periodized as in Lemma 13; the heat kernel and the finite variance correction are replaced by their periodized counterparts. Let $p_n=p/n$. For each $\widetilde\alpha>\alpha$ and $\widetilde\sigma>\sigma$, with probability one there exists a sequence $M_k\to\infty$ such that for all $n=1,2,3$,

$$
\begin{aligned}
\sup_k\,\sup_{0<t\le T} t^{(n-1)\widetilde\alpha}\|Z_{M_k}^{[n]}(t)\|_{B^{-\alpha,\sigma}_{p_n,\infty}}&<\infty,\\
\lim_{k\to\infty}\sup_{0<t\le T}t^{(n-1)\widetilde\alpha}\|Z_{M_k}^{[n]}(t)-Z^{[n]}(t)\|_{B^{-\widetilde\alpha,\widetilde\sigma}_{p_n,\infty}}&=0.
\end{aligned}
$$

The finite correction uses time $1$ as subtraction reference. It differs from renormalizing anew with the variance at every observation time.

## Depends on

- [Space-time white noise](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md) (unit intensity)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md) (dyadic blocks)
- [Stochastic convolution and Da Prato–Kwapień–Zabczyk factorization method](stochastic-convolution-and-factorization-method.md) (the zero-start linear term)
- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](wiener-chaos-and-wick-powers-of-gaussian-fields.md) (Gaussian Wick convention)

## Proof depends on

- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](wiener-chaos-and-wick-powers-of-gaussian-fields.md)

## Expansion

Record the periodized iterated heat kernels and the covariance and time-increment estimates of Theorem 5.1, the initial-condition approximation of Lemma 13, and the weighted multiplication and smoothing estimates used in Corollary 4. Keep the stronger weighted bound distinct from convergence in the weaker spatial weight and regularity norm.

## Sources

- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, [journal version](https://doi.org/10.1214/16-AOP1116), (4.1)–(4.3), p. 2426; (5.16)–(5.18) and Theorem 5.1, pp. 2431–2433; Lemma 13, pp. 2439–2441; (5.41)–(5.42) and Remark 20, pp. 2441–2442; Corollary 4 and its proof, pp. 2443–2444.
