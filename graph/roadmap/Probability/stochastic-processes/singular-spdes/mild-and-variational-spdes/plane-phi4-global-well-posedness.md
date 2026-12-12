# Global well-posedness for the dynamic Φ⁴ model in the plane

On $\mathbb R^2$ let $B^{s,\sigma}_{r,q}$ be the completion of $C_c^\infty$ for the norm of the [inhomogeneous dyadic blocks](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md) with spatial weight $(1+|z|^2)^{-\sigma/2}$: use the $\ell^q$ norm of $(2^{js}\|\Delta_j f\|_{L^r((1+|z|^2)^{-\sigma/2}\,dz)})_{j\ge-1}$. Fix $a\in\mathbb R$ and let $\xi$ be unit-intensity white noise on $\mathbb R_+\times\mathbb R^2$, the isonormal Gaussian process for real $L^2(dr\,dz)$ specified on the [weighted Wick enhancement page](plane-phi4-weighted-wick-enhancement.md). For deterministic $X_0$, let $Z=e^{t\Delta}X_0+U$ with the zero-start convolution $U$ defined on that page, so $Z$ is the heat part for $\partial_t Z=\Delta Z+\xi$. Use its enhancement $(Z,Z^{[2]},Z^{[3]})$ with the fixed reference time of (5.42).

Let $\beta<2$, $\sigma>2$, and take $\alpha>0$ sufficiently small and $p<\infty$ sufficiently large as in Theorem 1.1. If $X_0\in B^{-\alpha,\sigma}_{3p,\infty}$, then with probability one there exists a unique $Y\in C([0,\infty),B^{\beta,\sigma}_{p/9,\infty})$ satisfying, for $t\ge0$,

$$
Y(t)=\int_0^t e^{(t-s)\Delta}\bigl(-Y(s)^3-3Y(s)^2 Z(s)-3Y(s)Z^{[2]}(s)-Z^{[3]}(s)+a(Y(s)+Z(s))\bigr)\,ds.
$$

Use the weighted Besov product, the continuous extension of smooth multiplication with the regularity and integrability rules of §3.3 and §4.1; the time integral is the mild Duhamel integral (1.8). The full field is $X=Y+Z$; it is the heat part $Z$, not $Y$, that starts at $X_0$. The result is an existence and uniqueness statement in polynomially weighted spaces on the plane. It does not assert the torus estimate uniform in the starting distribution.

## Depends on

- [Isonormal Gaussian process and Gaussian Wick powers](wiener-chaos-and-wick-powers-of-gaussian-fields.md)
- [Heat semigroup in Besov spaces](../paracontrolled-distributions/parabolic-schauder-estimates-in-besov-spaces.md) (semigroup notation and mild Duhamel integral)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md) (dyadic decomposition; the weight and completion are specified above)
- [Planar Wick data and convergence of periodic approximations](plane-phi4-weighted-wick-enhancement.md)

## Proof depends on

- [Planar Wick data and convergence of periodic approximations](plane-phi4-weighted-wick-enhancement.md)
- [Global periodic remainder with the initial datum in the heat part](periodic-phi4-heat-start-global-remainder.md) (the periodic approximants in Theorem 8.1)

## Expansion

Record the application of Theorem 6.1 in (8.1): the remainder has initial data zero, and the coefficient tuple is the periodic Wick enhancement built from the heat equation initialized by the periodized datum. Do not substitute the unit-torus equation starting the heat convolution at zero. Record the weighted energy estimates and equicontinuity of §7, the compactness argument for existence in Theorem 8.1, and the weighted irregular-potential uniqueness result of Theorem 9.1 applied to the difference of two solutions in Theorem 9.2.

## Sources

- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, [journal version](https://doi.org/10.1214/16-AOP1116), (1.5)–(1.8) and Theorem 1.1, pp. 2401–2402; §3.3, Corollaries 1–2, pp. 2417–2418, with §4.1/(4.1)–(4.3), p. 2426 (weighted multiplication and norm); Definition 4, p. 2428; (5.42) and Remark 20, p. 2442; Theorems 8.1, p. 2467, and 9.1–9.2, pp. 2469–2474.
