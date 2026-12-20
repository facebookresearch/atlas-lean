# Regular laws on a dyadic cell

Let $n\ge0$ and let $C$ be a [cell](../cell.md) of level $\ell(C)$, identified with its [carrier](../carrier.md). A measure $\mu$ on $\mathbb R^n$ is regular on $C$ if $\mu(C)=1$ and every [strict descendant](../strict-descendant.md) $R$ of $C$ satisfies

$$
\mu(R)\le2\cdot2^{-n(\ell(R)-\ell(C))/2},
$$

twice the [heavy threshold](../heavy-threshold.md) at the level increment $\ell(R)-\ell(C)\ge1$.

## Depends on

- [Cell](../cell.md)
- [Carrier](../carrier.md)
- [Strict Descendant](../strict-descendant.md)
- [Heavy Threshold](../heavy-threshold.md)

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianFiniteEntropy.lean#L180-L182)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=23), Definition 5.1, p. 23, with $\alpha=1/2$, for a probability supported on $C$ (preprint, 27 Sep 2026).
