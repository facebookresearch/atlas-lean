# The signal components of an outgoing law are its row slices

Use the outgoing law $\mu'$ of a block rule from the [spherical potential model](../models/gaussian-block-spherical-potential.md) and the [row slices](row-slice.md) $R_w$. For a measure $\nu$ on $\mathbb R^d\times[N]$, its signal component at a state $w$ is the image of $\nu$ restricted to $\mathbb R^d\times\{w\}$ under $(s,w)\mapsto s$. For every measure $\mu$ on $\mathbb R^d\times[N]$, every block rule $P$ and every state $w\in[N]$, the signal component of $\mu'$ at $w$ is $R_w$.

## Depends on

- [Spherical kernel potential and outgoing posterior laws](../models/gaussian-block-spherical-potential.md)
- [Row slices of a block rule](row-slice.md)

## Sources

- OpenAI, [`OAI.KernelPotential.FiniteMessage.component_outgoing`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/OutgoingLaws.lean#L39-L42).
