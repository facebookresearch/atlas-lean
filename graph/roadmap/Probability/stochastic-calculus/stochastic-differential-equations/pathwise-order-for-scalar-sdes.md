# Comparison theorem for one-dimensional stochastic differential equations

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space carrying an $(\mathcal F_t)$-Brownian motion $B$. Let $\sigma:\mathbb R\to\mathbb R$ satisfy $\lvert\sigma(x)-\sigma(y)\rvert\le h(\lvert x-y\rvert)$ for all $x,y$, where $h:[0,\infty)\to[0,\infty)$ is strictly increasing with $h(0)=0$ and $\int_0^\varepsilon h(u)^{-2}\,du=\infty$ for every $\varepsilon>0$. Let $b_1,b_2:\mathbb R\to\mathbb R$ be continuous with $b_1(x)\le b_2(x)$ for every $x$, at least one of them Lipschitz. For $i=1,2$ let $X^i$ be a continuous adapted process with

$$
X^i_t=X^i_0+\int_0^t\sigma(X^i_s)\,dB_s+\int_0^tb_i(X^i_s)\,ds\qquad(t\ge0),
$$

and suppose $X^1_0\le X^2_0$ almost surely. Then $\mathbb P\bigl(X^1_t\le X^2_t\text{ for all }t\ge0\bigr)=1$.

The filtration need not satisfy the usual conditions. Ikeda and Watanabe assume them, but the proof does not use them.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Real Brownian motion](../construction-of-brownian-motion/real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Itô processes and their quadratic variation](../it-s-formula/ito-processes-and-their-quadratic-variation.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Unit-mass kernels for an increasing diffusion modulus](unit-mass-kernels-for-an-increasing-modulus.md)
- [One-sided Yamada–Watanabe approximation](one-sided-yamada-watanabe-approximation.md)
- [Additivity of the Itô integral](../it-integral/ito-integral-add.md)
- [Homogeneity of the Itô integral](../it-integral/ito-integral-smul.md)
- [Itô's formula for Itô processes with locally integrable coefficients](../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Martingale property for progressive integrands](../it-integral/martingale-ito-integral-of-is-progressiv.md)
- [One-sided bound for a real Lipschitz map](../../../Topology/metric-spaces/lipschitz-maps/one-sided-bound-for-a-real-lipschitz-map.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), with both exponents equal to 2.
- [Countable conjunction commutes with almost everywhere](../../bayesian-statistics/dirichlet-process/ae-forall-mem-icc.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)

## Sources

- N. Ikeda and S. Watanabe, [*A comparison theorem for solutions of stochastic differential equations and its applications*](https://ocu-omu.repo.nii.ac.jp/record/2008526/files/111F0000002-01403-14.pdf#page=2), Osaka J. Math. 14 (1977), 619–633, Theorem 1.1 and its proof, pp. 619–622. The non-strict drift version there assumes pathwise uniqueness for one equation and the usual conditions on the filtration. Page 621 gives the stopped second-order estimate.
- Z. Fu and Z. Li, [*Stochastic equations of non-negative processes with jumps*](https://doi.org/10.1016/j.spa.2009.11.005), Stochastic Processes and their Applications 120 (2010), 306–330. In the [author manuscript](https://arxiv.org/pdf/0802.0933v1), the proof of Theorem 5.4 on p. 21 uses one-sided approximations for two solutions of the same equation.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999, Chapter IX, Section 3 (not read; unverified).
- N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed., North-Holland, 1989, Chapter VI (not read; unverified).
