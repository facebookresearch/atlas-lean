# Star-scale-invariant Gaussian cutoffs

Let $d\ge 1$ and let $k:\mathbb R^d\to\mathbb R$ be a positive-definite covariance kernel of class $C^1$, with compact support and $k(0)=1$. Work on a common probability space $(\Omega,\mathcal F,\mathbb P)$ and write $\mathbb E$ for expectation under $\mathbb P$. The star-scale-invariant cutoff family in the following construction is a jointly centered Gaussian family $(X_t(x))_{t\ge0,\,x\in\mathbb R^d}$ with

$$\mathbb E[X_s(x)X_t(y)]=\int_1^{e^{s\wedge t}}k(u(x-y))\,\frac{du}{u}.$$

Require that the sample paths $(t,x)\mapsto X_t(x)$ be jointly continuous on compact time–space sets. The covariance fixes $\mathbb E[X_t(x)^2]=t$, and the increments in $t$ are independent as spatial fields. The scale parameter is $\varepsilon=e^{-t}$, with $h_\varepsilon(x)=X_t(x)$. At criticality write $\gamma_c=\sqrt{2d}$ and use the [critical chaos approximations](../critical-gmc-derivative-martingale.md) with this cutoff, so $M_t^{\gamma_c}(dx)=e^{\gamma_c X_t(x)-dt}\,dx$ and $M'_t(dx)=(\gamma_c t-X_t(x))M_t^{\gamma_c}(dx)$.

## Depends on

- [Log-correlated Gaussian field](../log-correlated-gaussian-field.md)
- [Critical Gaussian multiplicative chaos derivative martingale](../critical-gmc-derivative-martingale.md)
- [Positive-definite kernel](../../../../Analysis/hilbert-spaces/positive-definite-kernels/is-pos-def-kernel.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

None.

## Sources

- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Critical Gaussian multiplicative chaos: Convergence of the derivative martingale*, Ann. Probab. 42 (2014), 1769–1808, <https://doi.org/10.1214/13-AOP890>; [electronic reprint](https://arxiv.org/abs/1206.1671v3), §2.1 (the common probability space), §2.2, eqs. (6)–(7), §3, the definition of $M'_t$, and Appendix A.1, Proposition 13 and its proof.
- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), 283–330, <https://doi.org/10.1007/s00220-014-2000-6>; locators in [arXiv:1212.0529v3](https://arxiv.org/abs/1212.0529v3), §2.1 (the common probability space), §2.2, eqs. (11)–(12), pp. 6–7.
