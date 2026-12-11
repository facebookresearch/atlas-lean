# Synthetic Gaussian projection information bound

Take $p=f\sigma_d$ to be a probability on $\mathbb R^d$, where $\sigma_d$ is normalized unit-sphere measure and $f$ is a nonnegative real Borel-measurable density.

There is an absolute $C>0$ such that for every $d\ge16$, the linked experiment with $k=\lfloor d/8\rfloor$, $\ell=\lfloor d/2\rfloor$, and a deterministic measurable $N$-valued message with $N\ge1$ satisfies, if $L\ge1$ and $f\le L$ pointwise,

$$
I(S;W\mid B,BS)\le \log N/\lfloor d/8\rfloor+C[d+\log(1+\log L)].
$$

Information is extended nonnegative; the real right-hand side is embedded in the extended nonnegative reals. Logs are natural.

## Depends on

- [Gaussian exact-label message and independent side experiment](exact-label-block-experiment.md)

## Proof depends on

- [Gaussian replica information bound with general widths](gaussian-replica-information-general.md)
- [Entropy is at most the logarithm of the alphabet size](../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)
- [Entropy in nats and entropy in bits](../../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md)

## Sources

- [Pinned exact statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L192-L202)
- [Named Lean proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Information/HeadlineInformation.lean#L68-L85)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, Proposition 8.1, p. 39](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
