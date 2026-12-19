# Incidence information at quarter-dimensional side width

Take $p=f\sigma_d$ to be a probability on $\mathbb R^d$, where $\sigma_d$ is normalized unit-sphere measure and $f$ is a nonnegative real Borel-measurable density.

There are absolute $C>0,d_0$ such that for every $d\ge d_0$, the linked experiment with $k=\lfloor d/16\rfloor$, $\ell=\lfloor d/4\rfloor$, and any Markov message kernel with $N\ge1$ possible values satisfies, if $F\ge1$ and $f\le F$ pointwise,

$$
I(S;W\mid B,BS)\le \log N/\lfloor d/16\rfloor+Cd+C\log(1+\log F).
$$

Information is extended nonnegative; the real right-hand side is embedded in the extended nonnegative reals. Logs are natural.

## Depends on

- [Gaussian exact-label message and independent side experiment](exact-label-block-experiment.md)

## Proof depends on

- [Gaussian replica information bound with general widths](gaussian-replica-information-general.md)
- [Entropy is at most the logarithm of the alphabet size](../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)
- [Entropy in nats and entropy in bits](../../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md)

## Sources

- [Pinned exact statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L204-L213)
- [Named Lean proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Information/HeadlineInformation.lean#L87-L104)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, Proposition 9.1, p. 47](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
