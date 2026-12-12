# Gaussian replica information at doubled block width

Take $p=f\sigma_d$ to be a probability on $\mathbb R^d$, where $\sigma_d$ is normalized unit-sphere measure and $f$ is a nonnegative real Borel-measurable density.

There are absolute $C>0$ and $d_0$ such that for every $d\ge d_0$, the linked experiment with $k=2\lfloor d/16\rfloor$ and $\ell=4k$, any finite nonempty alphabet and any Markov message kernel satisfies, if $f\le L$ pointwise for a finite real $L$,

$$
I(S;W\mid B,BS)\le H(W)/(k+1)+Cd+C\log(2+\log L).
$$

Information is extended nonnegative; the real right-hand side is embedded in the extended nonnegative reals. Logs are natural.

## Depends on

- [Gaussian exact-label message and independent side experiment](exact-label-block-experiment.md)

## Proof depends on

- [Gaussian replica information bound with general widths](gaussian-replica-information-general.md)

## Sources

- [Pinned exact statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L78-L90)
- [Named Lean proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Information/HeadlineInformation.lean#L31-L50)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, Theorem 1.1, p. 3](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
