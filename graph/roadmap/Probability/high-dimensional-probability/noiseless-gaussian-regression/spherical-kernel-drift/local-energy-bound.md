# Energy bound for one incoming state

Let $\sigma_d$ be the spherical reference law of the [spherical potential model](../models/gaussian-block-spherical-potential.md), $E$ the [mass-weighted kernel potential](mass-weighted-potential.md), and $r_w$ the [row-averaged response](row-averaged-response.md) of a local transition rule with $k=\lfloor d/16\rfloor$ rows. For every $d\ge16$, every $N\ge1$, every finite measure $\rho$ on $\mathbb R^d$ with $\rho\le\sigma_d$, and every local transition rule into $N$ states, writing $a=\rho(\mathbb R^d)$ and $r_w\rho$ for $\rho$ reweighted by the density $r_w$,

$$
\sum_{w=1}^NE(r_w\rho)\le E(\rho)+a\Bigl(95d+\frac{6\log(1/a)}{d}+\frac{2\log N}{d}+\frac{\log N}{\lfloor d/16\rfloor}\Bigr),
$$

where $\log(1/a)$ is read as $0$ when $a=0$.

## Depends on

- [Mass-weighted kernel potential](mass-weighted-potential.md)
- [Row-averaged response of a local transition rule](row-averaged-response.md)
- [Spherical kernel potential and outgoing posterior laws](../models/gaussian-block-spherical-potential.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Expansion

Isolate the bound for a probability measure $\nu\le H\sigma_d$ with $H\ge1$: with $m_w=\int r_w\,d\nu$ and $\nu_w$ the measure with density $r_w/m_w$ with respect to $\nu$ (the zero measure when $m_w=0$),

$$
\sum_wm_w\,\Phi(\nu_w)\le\Phi(\nu)+95d+\frac{6\log H}{d}+\frac{2\log N}{d}+\frac{\log N}{\lfloor d/16\rfloor},
$$

the cited `borel_bound`, and the rescaling of $E$ under multiplication of a probability measure by a constant. The probability form needs a uniform comparison of the old and updated, label-conditioned Riesz potentials under actual Gaussian rows, and positive-mass posterior domination with the correct rescaling. Do not replace the actual coupling of rows and labels by independent labels.

## Sources

- OpenAI, [`OAI.KernelPotential.MassPotential.local_energy_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/LocalEnergy.lean#L17-L59), using [`borel_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/GeneralDrift.lean#L41-L82).
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf) (preprint, September 27, 2026), §12.2, Proposition 12.6, stated on p. 82 and proved on pp. 83–84.
