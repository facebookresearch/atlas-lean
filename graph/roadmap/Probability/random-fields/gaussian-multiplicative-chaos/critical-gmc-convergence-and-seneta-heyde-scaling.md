# Seneta–Heyde scaling for star-scale-invariant critical Gaussian chaos

Let $X_t(x)$ be a star-scale-invariant Gaussian cutoff family on $\mathbb R^d$, $d\ge1$, as specified below. Set $\gamma_c=\sqrt{2d}$ and let $M'$ be the almost-sure locally weak limit of the derivative measures $M'_t(dx)=(\gamma_c t-X_t(x))e^{\gamma_c X_t(x)-dt}\,dx$. Then

$$\sqrt t\,M_t^{\gamma_c}(dx)\ \xrightarrow[t\to\infty]{\mathbb P}\ \sqrt{\frac{2}{\pi}}\,M'(dx),\qquad M_t^{\gamma_c}(dx)=e^{\gamma_c X_t(x)-dt}\,dx.$$

Convergence of measures is locally weak, against continuous compactly supported test functions. For each fixed bounded open set $A\subset\mathbb R^d$ and each $\eta>0$, the probability that $|\sqrt t\,M_t^{\gamma_c}(A)-\sqrt{2/\pi}\,M'(A)|>\eta$ tends to zero. In the cutoff variable $\varepsilon=e^{-t}$ the factor $\sqrt t$ is $\sqrt{\log(1/\varepsilon)}$.

## Depends on

- [Star-scale-invariant Gaussian cutoffs](critical-chaos/star-scale-invariant-gaussian-cutoffs.md)
- [Convergence of the critical derivative martingale for star-scale cutoffs](critical-chaos/star-scale-critical-derivative-martingale-convergence.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Seneta–Heyde ratio for barrier-truncated critical chaos](critical-chaos/critical-truncated-seneta-heyde-ratio.md)
- [Uniform integrability of the critical barrier truncation](critical-chaos/uniform-integrability-of-the-critical-truncation.md)
- [Bounded overshoot above the critical linear barrier](critical-chaos/bounded-overshoot-above-the-critical-linear-barrier.md)
- [Vanishing of the unscaled critical chaos](critical-chaos/vanishing-of-the-unscaled-critical-chaos.md)

## Expansion

Record the passage from the rooted ratio law to the original field law on events where the barrier is not crossed, including the limit of the denominator.

## Sources

- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), 283–330, <https://doi.org/10.1007/s00220-014-2000-6>; locators in [arXiv:1212.0529v3](https://arxiv.org/abs/1212.0529v3), §4, Theorem 5, p. 8, and Appendix B.3, p. 28.
- E. Powell, *Critical Gaussian chaos: convergence and uniqueness in the derivative normalisation*, Electron. J. Probab. 23 (2018), paper 31, <https://doi.org/10.1214/18-EJP157>, Theorem 2.6, p. 7, for locally weak convergence in the cutoff variable.
