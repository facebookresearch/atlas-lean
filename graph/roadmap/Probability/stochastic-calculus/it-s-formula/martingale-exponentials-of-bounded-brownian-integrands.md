# Stochastic exponentials of bounded Brownian integrands are martingales

Let $(\Omega,\mathcal A,Q)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$, let $d\ge1$, and let $X=(X^1,\ldots,X^d)$ be a $d$-dimensional $(\mathcal F_t)$-[Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) with $X_0=0$. Let $G=(G^1,\ldots,G^d)$ be an $\mathbb R^d$-valued [progressive](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) process that is uniformly bounded on every finite interval: for every $t\ge0$ there is a constant $c_t<\infty$ with $|G_s(\omega)|\le c_t$ for all $s\in[0,t]$ and all $\omega\in\Omega$. Put

$$L_t=\int_0^tG_s\cdot dX_s=\sum_{k=1}^d\int_0^tG^k_s\,dX^k_s,\qquad t\ge0,$$

where each $\int_0^tG^k_s\,dX^k_s$ is the [localized Itô integral](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md). The page assumes that $(\mathcal F_t)$ is right-continuous and that $\mathcal F_0$ contains every $Q$-null set of $\mathcal A$.

Then $L$ is a continuous local martingale with $L_0=0$; almost surely, its [quadratic variation](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md) is $\langle L\rangle_t=\int_0^t|G_s|^2\,ds$ for all $t\ge0$, so that $\langle L\rangle_t$ is bounded for every finite $t$; and the process

$$Z_t=\exp\Bigl(L_t-\frac12\langle L\rangle_t\Bigr)=\exp\Bigl(\int_0^tG_s\cdot dX_s-\frac12\int_0^t|G_s|^2\,ds\Bigr),\qquad t\ge0,$$

is a [martingale](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md) on $[0,\infty)$ with respect to $(\mathcal F_t)$ and $Q$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](multidimensional-ito-formula-and-covariation.md)
- [Novikov and Kazamaki criteria for uniform integrability of stochastic exponentials](../stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/novikov-and-kazamaki-martingale-criteria.md)

## Sources

- A. Eberle, *Introduction to Stochastic Analysis*, lecture notes, University of Bonn, version of July 14, 2025, [PDF](https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay/download?path=%2F&files=IntroStochAnalysis2025.pdf), Section 7.3: the setting of Girsanov's theorem and $[L]_t=\int_0^t|G_s|^2ds$, pp. 133–134; Theorem 7.13 (Novikov) and its proof, pp. 135–136; Example (Bounded drifts), p. 136.
