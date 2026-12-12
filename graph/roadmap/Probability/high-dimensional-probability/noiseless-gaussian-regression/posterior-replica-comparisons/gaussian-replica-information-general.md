# Gaussian replica information bound with general widths

Take $p=f\sigma_d$ to be a probability on $\mathbb R^d$, where $\sigma_d$ is normalized unit-sphere measure and $f$ is a nonnegative real Borel-measurable density.
 Assume $0\le f\le L$ pointwise with $L\ge1$. Use the linked exact-label block experiment with $N\ge1$ and natural $d,k,\ell,m$ satisfying

$$
4k+m+2\le d,\qquad k,m\ge1,\qquad k+m\le\ell,\qquad d\le32k,\qquad\ell\le16k.
$$

Then

$$
I(S;W\mid B,BS)\le\frac{H(W)}{m+1}+(100+\pi)d+\log(1+d+\log L).
$$

Information is extended nonnegative; the real right-hand side is embedded in the extended nonnegative reals. Logs are natural.

## Depends on

- [Gaussian exact-label message and independent side experiment](exact-label-block-experiment.md)

## Proof depends on

- [Finite equal-label measure identity for posterior replicas](equal-label-measure-identity.md)
- [Joint measurability and density agreement at an equal replica label](density-agreement-at-equal-labels.md)

## Expansion

Link the replica information inequality, the correlation-loss comparison at arbitrary widths, and the cutoff estimates for its comparison cost. The actual-row bounds in the surrounding topic concern different laws and do not replace this comparison.

## Sources

- [Named proof `gaussian_replica_information` and its real-density version](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Information/GenericInformationBound.lean#L26-L71)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
