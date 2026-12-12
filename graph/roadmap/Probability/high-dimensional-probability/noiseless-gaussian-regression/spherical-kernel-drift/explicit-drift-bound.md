# Explicit drift bound for the spherical kernel potential

Use $\sigma_d$, $\Phi$, block rules and their outgoing laws $\mu'$ from the [spherical potential model](../models/gaussian-block-spherical-potential.md), with $k=\lfloor d/16\rfloor$ rows per block, and the state average $\overline\Phi(\mu)=\sum_{v}\mu_v(\mathbb R^d)\,\Phi(\mu_v(\mathbb R^d)^{-1}\mu_v)$ over the signal components $\mu_v$ of a probability measure $\mu$ on $\mathbb R^d\times[N]$, where $[N]$ is a set of $N$ states and a state of mass zero contributes zero.

For every $d\ge16$, every $N\ge1$, every probability measure $\mu$ on $\mathbb R^d\times[N]$ whose signal marginal is $\sigma_d$, and every block rule,

$$
\overline\Phi(\mu')\le\overline\Phi(\mu)+95d+\frac{6\log N}{d}+\frac{2\log N}{d}+\frac{\log N}{\lfloor d/16\rfloor}.
$$

No bound on $N$ in terms of $d$ is assumed.

## Depends on

- [Spherical kernel potential and outgoing posterior laws](../models/gaussian-block-spherical-potential.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [The signal components of an outgoing law are its row slices](outgoing-components.md)
- [Row-slice decomposition by incoming state](row-slice-decomposition.md)
- [Mixture subadditivity of the mass-weighted potential](mixture-subadditivity.md)
- [Energy bound for one incoming state](local-energy-bound.md)
- [Entropy is at most the logarithm of the alphabet size](../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)
- [Entropy in nats and entropy in bits](../../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md)

## Sources

- OpenAI, [`OAI.KernelPotential.FiniteMessage.actual_row_drift_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/Main.lean#L52-L75).
