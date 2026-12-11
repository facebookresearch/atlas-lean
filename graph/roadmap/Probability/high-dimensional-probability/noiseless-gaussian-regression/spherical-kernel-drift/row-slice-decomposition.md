# Row-slice decomposition by incoming state

Use block rules from the [spherical potential model](../models/gaussian-block-spherical-potential.md), the [row slices](row-slice.md) $R_w$ and the [row-averaged response](row-averaged-response.md) of a local transition rule, with $k=\lfloor d/16\rfloor$ rows. For a block rule $P$ and a state $v$, the local rule of $P$ at $v$ is $q(X,y;w)=P(v,X,y;w)$; write $r^{(v)}_w$ for its row-averaged response. For every finite measure $\mu$ on $\mathbb R^d\times[N]$, every block rule $P$ and every state $w$,

$$
R_w=\sum_{v\in[N]}r^{(v)}_w\,\mu_v,
$$

where $\mu_v$ is the signal component of $\mu$ at $v$, the image of $\mu$ restricted to $\mathbb R^d\times\{v\}$ under $(s,v)\mapsto s$, and $r^{(v)}_w\mu_v$ is $\mu_v$ reweighted by the density $r^{(v)}_w$.

## Depends on

- [Spherical kernel potential and outgoing posterior laws](../models/gaussian-block-spherical-potential.md)
- [Row slices of a block rule](row-slice.md)
- [Row-averaged response of a local transition rule](row-averaged-response.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Measurable transition Weight](../measurable-transition-weight.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Marginal of a measure with density on a finite product](../../../../MeasureTheory/integration/products-of-measures-with-densities/map-remove-nth-with-density.md)
- [Integral of a nonnegative integrable function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)

## Expansion

State the integrability and measurability of the row-averaged response, including joint measurability after fixing each incoming state in the block rule. Isolate the lower-integral identities for a measurable pushforward, reweighting a measure by a density, and integration against a product measure. State the finite state-fiber split for the lower integral and its use in identifying measures by nonnegative test functions. Keep the real-to-lower integral conversion for the bounded nonnegative response.

## Sources

- OpenAI, [`OAI.KernelPotential.FiniteMessage.localRule`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/OutgoingLaws.lean#L18-L22) and [`rowSlice_eq`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/OutgoingLaws.lean#L48-L73).
