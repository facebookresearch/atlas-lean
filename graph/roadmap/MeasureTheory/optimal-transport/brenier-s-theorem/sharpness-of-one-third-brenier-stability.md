# Three-atom sharpness of one-third Brenier stability, as a statement

For every $d\ge2$, real $\alpha>1/3$ and $C>0$, put $Q=[-1,1]^d$ and let $\sigma$ be normalized Lebesgue measure on $Q$. This is the statement that there are distinct probability measures $\mu,\nu$ supported on $Q$, each consisting of exactly three distinct atoms in $Q$ with strictly positive weights totaling one, and Borel transports $T_\mu,T_\nu$ from $\sigma$ to the two targets, such that each graph plan is the unique minimum-cost quadratic probability coupling for its respective source and target, and in the quadratic Wasserstein metric the targets satisfy $0<W_2(\mu,\nu)$ and

$$C W_2(\mu,\nu)^\alpha < \left(\int\|T_\mu-T_\nu\|^2\,d\sigma\right)^{1/2}.$$

Delalande and Mérigot (2023) proved Hölder stability estimates for Brenier maps under variations of the target measure, and wrote: "We do not know whether the Hölder exponents in this theorem are optimal." A proof of the statement here has been claimed in an OpenAI preprint, "Sharp One-Third Stability of Brenier Maps" (25 September 2026).

## Depends on

- [Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein.md), in the finite-cost quadratic specialization.
- [Linearized quadratic transport distance](linearized-quadratic-transport-distance.md).

## Proof depends on

- [Brenier's theorem](brenier.md).

## Expansion

The [linearized quadratic transport distance](linearized-quadratic-transport-distance.md) identifies the right-hand side as the distance obtained by comparing the two Brenier maps on the same source. The sharpness argument still needs an explicit pair of three-atom targets, verification of their optimal graph couplings, and an upper bound on the positive target Wasserstein distance together with a lower bound on the map discrepancy that rules out every exponent greater than $1/3$.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Problem358.one_third_exponent_is_sharp` in the challenge file [lean/ComparatorChallenges/Brenier.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Brenier.lean), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Brenier.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/374.md)
- A. Delalande and Q. Mérigot, *Quantitative stability of optimal transport maps under variations of the target measure*, Duke Mathematical Journal 172 (2023), no. 17, <https://doi.org/10.1215/00127094-2022-0106>: Section 1; read in the authors' deposit, <https://hal.science/hal-03164147v2>.
- OpenAI, *Sharp One-Third Stability of Brenier Maps* (25 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-One-Third-Stability-of-Brenier-Maps-September-25-2026/article.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
