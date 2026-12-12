# Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation

Let $z\in(1/2,2/3)$ and fix the full initial datum $u_0\in c^{-z}(\mathbb T^3)$, where $c^{-z}$ is the smooth closure for the $\mathcal C^{-z}$ norm. Use the stationary field $X$ and its projected driving white noise $\xi$ in the Fourier normalization of the [stationary heat field](stationary-heat-field-counterterms.md). With the same spatial multiplier $M_\varepsilon$ on all terms, set $X^\varepsilon=M_\varepsilon X$, $\xi^\varepsilon=M_\varepsilon\xi$ and $u_0^\varepsilon=M_\varepsilon u_0$. Let $u^\varepsilon$ be the local solution, with local lifetime $T_\varepsilon$, of

$$
(\partial_t-\Delta)u^\varepsilon=-(u^\varepsilon)^3+(3C_1^\varepsilon-9C_2^\varepsilon)u^\varepsilon+\xi^\varepsilon,
\qquad u^\varepsilon(0)=u_0^\varepsilon,
$$

using the constants of Definition 4.2. The signed-product convention for this equation is $I=-H$, with $(a,b)=(C_1^\varepsilon,C_2^\varepsilon)$ in the positive lift and $b_I=-C_2^\varepsilon$ in the signed lift.

Use the limiting enhanced datum to solve the [local fixed point](local-fixed-point.md) with remainder initial datum $v_0=u_0-X(0)$. Write its solution as $(\Phi,\Phi')$, with local lifetime $T>0$, and set $u=X+\Phi$. In the regularized comparison let $\Phi^\varepsilon=u^\varepsilon-X^\varepsilon$ with initial datum $v_0^\varepsilon=u_0^\varepsilon-X^\varepsilon(0)$ and controlled pair $(\Phi^\varepsilon,\Phi^\varepsilon)$. Set $S_\varepsilon=\min(T,T_\varepsilon)$. For every $\lambda>0$,

$$
\lim_{\varepsilon\downarrow0}\mathbb P\bigl(d_{L,S_\varepsilon}((\Phi^\varepsilon,\Phi^\varepsilon),(\Phi,\Phi'))>\lambda\bigr)=0,
$$

where $L$ denotes the common parameters of the controlled construction and $d_{L,S_\varepsilon}$ uses each pair's own enhancement on the common interval. The lifetimes used here are local times, not asserted to be maximal or global.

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
- [Convergence of the renormalized stationary heat data](enhanced-noise-convergence.md) (the model limit used in Corollary 3.13)

## Expansion

Record the pathwise matching of the smooth approximations with the signed controlled flow, the stationary contribution $P_tX(0)$ to the initial linear term, and convergence of the corrected remainder traces in the smooth-closure norm. Use the controlled-distance estimate on the common local interval and the model convergence in the initial-time weights, not an unweighted estimate across time zero.

## Sources

- R. Catellier and K. Chouk, *Paracontrolled distributions and the 3-dimensional stochastic quantization equation*, Ann. Probab. 46 (2018), 2621–2679, [DOI](https://doi.org/10.1214/17-AOP1235); locators refer to the [24 April 2017 journal manuscript](https://www.e-publications.org/ims/submission/AOP/user/submissionFile/17619?confirm=020c7c2c): (1)–(3), pp. 1–2 (zero mode and zero-start linear term); Corollary 1.5, p. 4 (mollification); (8) and stationary covariance, p. 7; the opening expansion of §3.2, p. 16, and Theorem 3.11, p. 21 (signed convention and initial heat term); Corollary 3.13 and Definition 4.2, p. 24 (coefficient and common-lifetime convergence); Theorem 4.3 and §4.1, pp. 25–26 (enhancement and heat-field convergence).
