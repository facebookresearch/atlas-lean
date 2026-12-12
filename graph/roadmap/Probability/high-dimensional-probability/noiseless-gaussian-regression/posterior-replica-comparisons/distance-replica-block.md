# Distance-bin information at a half-dimensional side width

Take $p=f\sigma_d$ to be a probability on $\mathbb R^d$, where $\sigma_d$ is normalized unit-sphere measure and $f$ is a nonnegative real Borel-measurable density.

There are absolute $C>0,d_0$ such that for every $d\ge d_0$, the linked experiment with $k=\lfloor d/16\rfloor$, $\ell=\lfloor d/2\rfloor$, any finite nonempty alphabet and any Markov message kernel satisfies, if $b\ge0$ and $f\le e^b$ pointwise,

$$
I(S;W\mid B,BS)\le H(W)/\lfloor d/8\rfloor+C(d+b/d).
$$

Information is extended nonnegative; the real right-hand side is embedded in the extended nonnegative reals. Logs are natural.

## Depends on

- [Gaussian exact-label message and independent side experiment](exact-label-block-experiment.md)

## Proof depends on

- [Gaussian replica information bound with general widths](gaussian-replica-information-general.md)

## Sources

- [Pinned exact statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L181-L190)
- [Named Lean proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Information/HeadlineInformation.lean#L52-L66)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, Theorem 5.1, pp. 21–22](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
