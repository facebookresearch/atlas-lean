# Mass-weighted kernel potential

Let $\Phi$ be the kernel potential of the [spherical potential model](../models/gaussian-block-spherical-potential.md). For a measure $\rho$ on $\mathbb R^d$, let $\hat\rho=\rho(\mathbb R^d)^{-1}\rho$, computed in the extended nonnegative reals with $0^{-1}=\infty$ and $\infty\cdot0=0$, so that $\hat0=0$, and define

$$
E(\rho)=\rho(\mathbb R^d)_{\mathbb R}\,\Phi(\hat\rho),
$$

where $t_{\mathbb R}$ is the real projection of an extended nonnegative real $t$, with $\infty_{\mathbb R}=0$. For a finite measure of positive mass, $E(\rho)=\rho(\mathbb R^d)\,\Phi(\rho/\rho(\mathbb R^d))$, and $E(0)=0$.

## Depends on

- [Spherical kernel potential and outgoing posterior laws](../models/gaussian-block-spherical-potential.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Sources

- OpenAI, [`OAI.KernelPotential.MassPotential.normalized` and `energy`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/MassPotential.lean#L17-L18).
