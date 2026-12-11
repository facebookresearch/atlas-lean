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

## Sources

- OpenAI, [`OAI.KernelPotential.FiniteMessage.localRule`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/OutgoingLaws.lean#L18-L22) and [`rowSlice_eq`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/OutgoingLaws.lean#L48-L73).
