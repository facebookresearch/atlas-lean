# Georgii-Nguyen-Zessin equation and Papangelou conditional intensity

A point process has a Papangelou conditional intensity exactly when its reduced Campbell measure is absolutely continuous with respect to Lebesgue measure times its law; finite-range Gibbs processes are those whose intensity is a Boltzmann factor.

**Theorem (Georgii–Nguyen–Zessin).** Let $\eta$ be a simple point process on $\mathbb R^d$ with locally finite intensity measure, viewed as a random element of the space $\mathbf N$ of locally finite simple counting measures, and let $C^!(dx,d\mu)=\mathbb E\sum_{x\in\eta}\mathbf 1\{(x,\eta\setminus\delta_x)\in(dx,d\mu)\}$ be its reduced Campbell measure on $\mathbb R^d\times\mathbf N$. The following are equivalent:

1. there is a measurable function $\lambda:\mathbb R^d\times\mathbf N\to[0,\infty)$, the Papangelou conditional intensity, such that for every measurable $f:\mathbb R^d\times\mathbf N\to[0,\infty]$

$$\mathbb E\sum_{x\in\eta}f(x,\eta\setminus\delta_x)=\mathbb E\int_{\mathbb R^d}f(x,\eta)\,\lambda(x,\eta)\,dx;$$

2. $C^!$ is absolutely continuous with respect to $dx\otimes\Pr_\eta$ on $\mathbb R^d\times\mathbf N$ (condition $\Sigma$), and then $\lambda=dC^!/d(dx\otimes\Pr_\eta)$.

Let $\phi:\mathbb R^d\to(-\infty,\infty]$ be an even, stable pair potential of finite range $R$ ($\phi(x)=0$ for $|x|>R$), let $z>0$, and for $\mu\in\mathbf N$ and $x\in\mathbb R^d$ let $E(x,\mu)=\sum_{y\in\mu,\,|y-x|\le R}\phi(x-y)\in(-\infty,\infty]$, a finite sum. Then $\eta$ is a Gibbs point process for $(\phi,z)$ (satisfies the Dobrushin–Lanford–Ruelle equations) if and only if (1) holds with $\lambda(x,\mu)=z\,e^{-E(x,\mu)}$.

## Expansion

- Measurability of point deletion $(x,\mu)\mapsto\mu-\delta_x$ on the pairs with $\mu(\{x\})=1$.
- The $\sigma$-finiteness of $C^!$ and its integral formula for nonnegative measurable functions.
- Under condition $\Sigma$, existence of a finite-valued measurable version of $dC^!/d(dx\otimes\Pr_\eta)$ and its almost-everywhere identification with the Papangelou intensity.
- Measurability and normalisation of the continuum Gibbs kernels on bounded regions given the exterior configuration.
- The Georgii–Nguyen–Zessin identity with intensity $z e^{-E}$ for continuum Gibbs processes and, conversely, the DLR conditional laws on bounded regions for any process satisfying this identity.

## Depends on

- [Poisson point process with finite intensity](../poisson-point-processes/poisson-point-process.md)
- [Gibbs specifications and the general DLR equation](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Integrating against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Absolute continuity of a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/with-density-absolutely-continuous.md)
- [Radon–Nikodym derivative of a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/rn-deriv-with-density.md)
- [Lebesgue decomposition theorem](../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Mecke equation](../poisson-point-processes/lintegral-lintegral-mecke.md)
- [Gibbs specifications and the general DLR equation](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md)
- [Slivnyak's theorem on Palm distributions of Poisson processes](slivnyak-palm-distribution-of-poisson-process.md)

## Sources

- X. X. Nguyen and H. Zessin, Integral and differential characterizations of the Gibbs process, Mathematische Nachrichten 88 (1979), 105-115, <https://doi.org/10.1002/mana.19790880109>.
- H.-O. Georgii, Canonical and grand canonical Gibbs states for continuum systems, Communications in Mathematical Physics 48 (1976), 31-51, <https://doi.org/10.1007/BF01609410>.
