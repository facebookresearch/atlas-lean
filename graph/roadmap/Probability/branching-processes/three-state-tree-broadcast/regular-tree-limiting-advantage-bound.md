# A positive lower bound for the limiting regular-tree advantage

Let $b\ge 2$ be an integer and $-1/2\le\lambda\le 1$ with $b\lambda^2>1$. Start with a uniform spin on $\{0,1,2\}$. Every vertex has exactly $b$ children. Conditional on their parent's spin, each child independently keeps that spin with probability $(1+2\lambda)/3$ and takes each specified other spin with probability $(1-\lambda)/3$. At depth zero observe the spin itself; at successor depth observe the multiset of the children's observations. Thus the data retain boundary spins and the unordered tree, but not interior spins.

Let $a_n$ be the expected total variation of the root posterior from the uniform prior at depth $n$: use the conditional root probabilities at observations of positive mass and the uniform prior at observations of zero mass. Then $a_n$ converges to a real limit $L$ satisfying

$$
L\ge\frac{1}{3C}>0,\qquad C=2+\frac{2(b^2-b)\lambda^2}{(b\lambda)^2-b}.
$$

## Depends on

- [Three-state broadcast law and multiset observations](three-state-multiset-observation.md)

## Proof depends on

- [Convergence of the regular-tree advantage to its infimum](regular-tree-advantage-infimum.md)
- [A depth-uniform lower bound for the regular-tree advantage](regular-tree-advantage-lower-bound.md)

## Remarks

For the qualitative statement above Kesten–Stigum in the joint-weight formulation, see [Three-state reconstruction on a regular tree above Kesten–Stigum](regular-tree-above-kesten-stigum.md).

## Sources

- [Claimed statement: regular_supercritical (positive-limit statement)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateSupercritical.lean#L53-L99).
- [Claimed proof of the lower bound on the limit and its regular-tree specialization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Supercritical.lean#L329-L362).
- [Scope of the formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/229.md#L7-L18).
- [*The exact reconstruction threshold for the three-state symmetric channel*, §1.1 and Proposition 2.7](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-exact-reconstruction-threshold-for-the-three-state-symmetric-channel-September-25-2026/paper.pdf). The source is a preprint; no published version is listed.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
