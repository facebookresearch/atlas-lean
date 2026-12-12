# Mollifier universality for star-scale critical Gaussian chaos

Let $h$ have the star-scale-invariant covariance kernel $K(x,y)=\int_1^\infty k(u(x-y))\,du/u$ of the cutoff construction below, with $h$ and the cutoff family realized by the same scale decomposition. Use the kernel class of Powell §2.1 (in particular, the $C^1$, compactly supported, radial covariance kernels of the cutoff construction). Let $\theta$ be a probability measure giving mass one to the closed unit ball $\{u\in\mathbb R^d:|u|\le1\}$, with Hölder-continuous density and $\sup_{|v|\le5}\int |u-v|^{-1/2}\,\theta(du)<\infty$. Write $h_\varepsilon(x)=(h,\theta_{\varepsilon,x})$, where $\theta_{\varepsilon,x}$ is the image of $\theta$ under $u\mapsto x+\varepsilon u$. Define $D_\varepsilon$ and $M_{\sqrt{2d},\varepsilon}$ using the actual variance of $h_\varepsilon(x)$ as in the linked normalization.

As $\varepsilon\downarrow0$, $D_\varepsilon$ and $\sqrt{\pi/2}\sqrt{\log(1/\varepsilon)}\,M_{\sqrt{2d},\varepsilon}$ converge weakly in probability on bounded subdomains, against continuous compactly supported test functions, to the same derivative cutoff limit $M'$, independently of $\theta$.

## Depends on

- [Star-scale-invariant Gaussian cutoffs](star-scale-invariant-gaussian-cutoffs.md)
- [Convergence of the critical derivative martingale for star-scale cutoffs](star-scale-critical-derivative-martingale-convergence.md)
- [Critical Gaussian multiplicative chaos derivative martingale](../critical-gmc-derivative-martingale.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Seneta–Heyde scaling for star-scale-invariant critical Gaussian chaos](../critical-gmc-convergence-and-seneta-heyde-scaling.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](../kahane-convexity-inequality.md)

## Expansion

Record the covariance comparison of the mollified and cutoff fields and the derivative-normalization transfer from the Seneta–Heyde limit.

## Sources

- E. Powell, *Critical Gaussian chaos: convergence and uniqueness in the derivative normalisation*, Electron. J. Probab. 23 (2018), paper 31, <https://doi.org/10.1214/18-EJP157>, §1, (1.2)–(1.3) and Theorem 1.2, p. 3; §2.1, (2.2); §2.4, Theorems 2.6–2.7, pp. 7–8, and §4.
- J. Junnila and E. Saksman, *Uniqueness of critical Gaussian chaos*, Electron. J. Probab. 22 (2017), paper 11, <https://doi.org/10.1214/17-EJP28>; [arXiv:1506.05099v2](https://arxiv.org/abs/1506.05099v2), Theorem 1.1 and §4, for covariance comparison and convergence in probability in the Seneta–Heyde approach.
