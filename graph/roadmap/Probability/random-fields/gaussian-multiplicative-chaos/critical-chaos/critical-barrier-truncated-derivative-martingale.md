# Barrier-truncated critical derivative martingale

Let $X_t(x)$ be a star-scale-invariant cutoff family as linked below, and set $\gamma_c=\sqrt{2d}$. Fix a nonempty bounded open set $A\subset\mathbb R^d$ and $\beta>0$. Let $\mathcal F_t=\sigma(X_s(y):0\le s\le t,\ y\in\mathbb R^d)$ and put

$$\tau_x^\beta=\inf\{s>0:X_s(x)-\gamma_c s>\beta\},\qquad f_t^\beta(x)=(\beta+\gamma_c t-X_t(x))\mathbf 1_{\{\tau_x^\beta>t\}}e^{\gamma_c X_t(x)-dt},$$

where the infimum of the empty set is $\infty$. Then $Z_t^\beta(A)=\int_A f_t^\beta(x)\,dx$ is a continuous nonnegative $\mathcal F_t$-martingale under the original field law, with $\mathbb E[Z_t^\beta(A)]=\beta |A|$ ($|A|$ is Lebesgue measure).

## Depends on

- [Star-scale-invariant Gaussian cutoffs](star-scale-invariant-gaussian-cutoffs.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Existence of Brownian motion](../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)
- [Optional stopping for right-continuous martingales](../../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)

## Sources

- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Critical Gaussian multiplicative chaos: Convergence of the derivative martingale*, Ann. Probab. 42 (2014), 1769–1808, <https://doi.org/10.1214/13-AOP890>; [electronic reprint](https://arxiv.org/abs/1206.1671v3), §3, the definitions after Theorem 4, and Appendix A.1, Proposition 13.
- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), 283–330, <https://doi.org/10.1007/s00220-014-2000-6>; locators in [arXiv:1212.0529v3](https://arxiv.org/abs/1212.0529v3), Appendix B, p. 15, definitions preceding §B.1 and the mean statement.
