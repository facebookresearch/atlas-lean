# Mixture subadditivity of the mass-weighted potential

Let $\sigma_d$ be the spherical reference law of the [spherical potential model](../models/gaussian-block-spherical-potential.md) and $E$ the [mass-weighted kernel potential](mass-weighted-potential.md). For every $d\ge16$, every $q\ge0$ and all finite measures $\rho_1,\dots,\rho_q$ on $\mathbb R^d$ with $\rho_i\le\sigma_d$ for each $i$,

$$
E\Bigl(\sum_{i=1}^q\rho_i\Bigr)\le\sum_{i=1}^qE(\rho_i).
$$

## Depends on

- [Mass-weighted kernel potential](mass-weighted-potential.md)
- [Spherical kernel potential and outgoing posterior laws](../models/gaussian-block-spherical-potential.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Finite-mixture convexity of the spherical kernel potential](finite-mixture-convexity.md)

## Sources

- OpenAI, [`OAI.KernelPotential.MassPotential.energy_mixture`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/MassPotential.lean#L64-L112).
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf) (preprint, September 27, 2026), §12.2, end of the proof of Proposition 12.6, p. 84.
