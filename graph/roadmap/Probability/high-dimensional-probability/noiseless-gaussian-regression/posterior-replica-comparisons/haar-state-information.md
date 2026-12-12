# Haar side-projection information for an update from a finite state

Let $d\ge64$. Take any joint probability law of a uniform unit-sphere signal $S$ and a finite nonempty old state $U$. Let $A$ consist of $\lfloor d/16\rfloor$ fresh independent standard Gaussian rows independent of $(S,U)$, and update to a finite nonempty alphabet with message $W$ by a Markov kernel of $(U,A,AS)$. Take $B$ to be $\lfloor d/4\rfloor$ rows obtained by normalized Gram–Schmidt from independent standard Gaussian rows, independently of $(S,U,A,W)$. There is an absolute $C>0$ such that

$$
I(S;W\mid U,B,BS)\le
\frac{H(W\mid U)}{\lfloor d/16\rfloor+1}+Cd+\log(1+Cd+H(U))
 + C\frac{H(U)+\log d}{d^2}.
$$

Use conditional KL and finite entropies in nats, with $H(W\mid U)=H(U,W)-H(U)$; the real right-hand side is embedded in the extended nonnegative reals. The side rows are Haar, not independent unnormalized Gaussian rows after the Gram–Schmidt operation.

## Depends on

- [Gaussian exact-label message and independent side experiment](exact-label-block-experiment.md)
- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)

## Proof depends on

- [Gaussian replica information bound with general widths](gaussian-replica-information-general.md)

## Expansion

Link the Gaussian-to-Haar conditional-information identity, the conditional spherical density bound at a positive-mass old state, and the finite-state averaging bound. The Gaussian message bound is a prerequisite, not a substitute for these conditional results.

## Sources

- [Pinned Haar side law, finite entropy and bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L255-L312)
- [Named proof `haarReplicaBlock` and general-width estimate](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Information/HaarStateBound.lean#L35-L95)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, Proposition 7.5, pp. 36–37](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
