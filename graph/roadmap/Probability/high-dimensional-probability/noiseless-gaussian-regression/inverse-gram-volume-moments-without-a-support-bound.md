# Inverse Gram-volume moments without a support bound

There are a real $C>0$ and a natural number $d_0$ such that for every $d\ge d_0$, every probability law $\nu$ on Euclidean $\mathbb R^d$ with

$$\nu(B(x,r))\le r^{(d-1)/2}\qquad(x\in\mathbb R^d,\ r>0),$$

where the balls are open, and every fixed $u\in\mathbb R^d$, the following holds. Set $k=\lfloor d/100\rfloor$. For $k$ independent samples $Z_i$ of law $\nu$, let

$$V=\left[\det(\langle Z_i-u,Z_j-u\rangle)_{i,j=1}^k\right]^{1/2}.$$

Then $\mathbb E[(V^{-1})^k]\le e^{Cdk}$ as an extended nonnegative integral. The reciprocal is the extended inverse at zero, not a default zero. The hypotheses impose no support or density bound.

## Proof depends on

- [Greedy-order inverse Gram-volume moment under all-scale ball control](greedy-order-inverse-gram-volume-moment.md)

## Proof outline

Any tuple of translated samples can be put in greedy order: at each step take a remaining vector with the largest residual norm after projection onto the span of the previous vectors. Permuting the tuple simultaneously permutes the Gram matrix's rows and columns, so it preserves the determinant and the extended inverse power. Consequently the unrestricted inverse integrand is bounded pointwise by the sum, over all $k!$ permutations, of the inverse integrand restricted to the greedy event in that order. A tuple need not have a unique greedy order. Since the product sample law is permutation-invariant, each summand has the same integral, so the [greedy-order estimate](greedy-order-inverse-gram-volume-moment.md) gives the bound $k!e^{E_{d,k}}3^k$ with $E_{d,k}$ as defined there.

For $d\ge300$ and $k=\lfloor d/100\rfloor$, we have $k\ge3$, $k\le d$, and $10k\le(d-1)/2$. The pinned estimate uses $k!\le k^k\le e^{dk}$ and bounds the exponential factors to obtain $k!e^{E_{d,k}}3^k\le e^{20dk}$. Thus $C=20$ and $d_0=300$ suffice; neither step discards singular tuples.

## Sources

- [Fixed-release named Lean theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/Main.lean#L15-L28), `OAI.AllScaleInverseVolume.inverse_volume_without_support`, and [permutation and constant estimates](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/InverseMoments.lean#L108-L192).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianInformation.json) and [public record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) for `GaussianInformation`.
- [Claimed statement: `GaussianInformation.lean`, lines 138–139](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L138-L139)
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md)
- [Accompanying manuscript: Localization costs and information growth for exact Gaussian observations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf) (unrefereed preprint, cited as background).
- [Pinned definitions used inline](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L112-L137)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
