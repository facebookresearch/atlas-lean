# Mollifier universality for critical chaos of the planar Gaussian free field

Let $h$ be the zero-boundary Gaussian free field on a bounded simply connected planar domain $D$, with Green function normalized to have unit logarithmic singularity. Let $\theta$ be a probability measure giving mass one to the closed unit disk $\{u\in\mathbb R^2:|u|\le1\}$ and satisfying $\sup_{|v|\le5}\int |u-v|^{-1/2}\,\theta(du)<\infty$. For $\operatorname{dist}(x,\partial D)>\varepsilon$, let $h_\varepsilon(x)=(h,\theta_{\varepsilon,x})$ with $\theta_{\varepsilon,x}$ the image of $\theta$ by $u\mapsto x+\varepsilon u$. This includes circle averages or smooth compactly supported probability densities in the unit disk. Set $\gamma_c=2$ and use $D_\varepsilon$ and $M_{2,\varepsilon}$ with the actual variance of $h_\varepsilon(x)$.

Then $D_\varepsilon$ and $\sqrt{\pi/2}\sqrt{\log(1/\varepsilon)}\,M_{2,\varepsilon}$ converge weakly in probability on $D$, against continuous compactly supported test functions, to the same positive, nontrivial, atomless random measure. The limit is independent of $\theta$ and is the derivative limit of the Dirichlet heat-kernel cutoff of this field, in the actual-variance normalization.

## Depends on

- [Continuum zero-boundary Gaussian free field](../../gaussian-free-field/continuum-gaussian-free-field.md)
- [Critical Gaussian multiplicative chaos derivative martingale](../critical-gmc-derivative-martingale.md)
- [Planar Dirichlet inner product and Green's function](../../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Circle averages of the planar GFF](../circle-average-process-of-the-gff.md)
- [Domain Markov property of the continuum GFF](../../gaussian-free-field/continuum-gff-domain-markov-property.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](../kahane-convexity-inequality.md)

## Expansion

Record the planar heat-kernel cutoff convergence and the covariance comparison with circle averages and the admissible convolutions. The circle-average field at one point and a spatially joint field need distinct estimates.

## Sources

- E. Powell, *Critical Gaussian chaos: convergence and uniqueness in the derivative normalisation*, Electron. J. Probab. 23 (2018), paper 31, <https://doi.org/10.1214/18-EJP157>, (1.2)–(1.3) and Theorem 1.1, p. 3; §2.2, pp. 5–6, for admissible examples; §2.4, Theorem 2.8, p. 8, and §3.
- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), 283–330, <https://doi.org/10.1007/s00220-014-2000-6>; locators in [arXiv:1212.0529v3](https://arxiv.org/abs/1212.0529v3), §6.1, eqs. (20)–(21) and Theorem 10, pp. 11–12, for the heat-kernel limit; Definition 11 and Remark 12 distinguish the conformal-radius-weighted measure.
