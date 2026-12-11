# Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation

Let $z\in(1/2,2/3)$ and $u_0\in\mathcal C^{-z}(\mathbb T^3)$. Use periodic space-time white noise $\xi$ with its spatial zero mode removed and the associated stationary heat field $X$ in the Catellier–Chouk normalization. Use the spatial Fourier mollifier with multiplier $f(\varepsilon k)$, with $f$ smooth, radial, compactly supported and $f(0)=1$. Write $\xi^\varepsilon=\sum_{k\ne0}f(\varepsilon k)\widehat\xi(k)e_k$ for the spatially mollified noise, where $\widehat\xi(k)$ is the $k$th spatial Fourier coefficient, and write $u_0^\varepsilon$ for the spatially mollified initial datum. Let $u^\varepsilon$ be the local solution with lifetime $T_\varepsilon$ of

$$
(\partial_t-\Delta)u^\varepsilon=-(u^\varepsilon)^3+(3C_1^\varepsilon-9C_2^\varepsilon)u^\varepsilon+\xi^\varepsilon,
\qquad u^\varepsilon(0)=u_0^\varepsilon,
$$

using the constants of Definition 4.2. Let $u=X+\Phi$ with $\Phi$ the local paracontrolled solution driven by the limiting enhanced datum, with local lifetime $T>0$. Set $S_\varepsilon=\min(T,T_\varepsilon)$ and $\Phi^\varepsilon=u^\varepsilon-X^\varepsilon$. Then for every $\lambda>0$,

$$
\lim_{\varepsilon\downarrow0}\mathbb P\bigl(d_{L,S_\varepsilon}(\Phi^\varepsilon,\Phi)>\lambda\bigr)=0,
$$

where $L$ denotes the common parameters of the controlled construction and $d_{L,S_\varepsilon}$ is its weighted controlled distance on the common interval. This is a local convergence statement; the comparison interval is the intersection of the two lifetimes.

## Depends on

- [Stationary heat field and its two renormalization constants](stationary-heat-field-counterterms.md)
- [Convergence of the renormalized stationary heat data](enhanced-noise-convergence.md)
- [Local paracontrolled fixed point for the 3D cubic equation](local-fixed-point.md)
- [The time-weighted controlled remainder for the 3D cubic equation](controlled-remainder.md)
- [The six-component enhanced data for the 3D cubic equation](enhanced-data.md)
- [Littlewood–Paley blocks and Besov–Hölder spaces](../littlewood-paley-decomposition-and-besov-spaces.md)
- [Isonormal Gaussian process](../../../../stochastic-calculus/stochastic-differential-equations/malliavin-calculus-and-rough-sdes/isonormal-gaussian-process-and-wiener-chaos.md)
- [Probability measure](../../../../foundations/probability-measures/is-probability-measure.md)
- [Convergence in probability](../../../../convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Stability of the local paracontrolled flow](local-stability.md)

## Expansion

Link the pathwise identification of smooth approximations with the controlled flow in the same renormalization convention, the controlled-distance estimate on the common lifetime, and the stochastic convergence of the model in the required opening-time weights.

## Sources

- R. Catellier and K. Chouk, *Paracontrolled distributions and the 3-dimensional stochastic quantization equation*, Ann. Probab. 46 (2018), 2621–2679, [DOI](https://doi.org/10.1214/17-AOP1235); locators refer to the [24 April 2017 journal manuscript](https://www.e-publications.org/ims/submission/AOP/user/submissionFile/17619?confirm=020c7c2c): §1, (1) and the zero-mode convention, pp. 1–2; the Fourier cutoff and mollified initial data in Corollary 1.5, p. 4; Corollary 3.13 (coefficient and common-lifetime distance), Theorem 3.11, and Definition 4.2, pp. 21 and 24. The two renormalized resonances are displayed before Theorem 4.3, p. 25.
