# One-third stability of Brenier maps, as a statement

Let $d\ge2$ and let $S\subset\mathbb R^d$ be compact, convex and have nonempty interior. Let $K\subset\mathbb R^d$ be compact and nonempty and put $\sigma=\operatorname{vol}(S)^{-1}\operatorname{vol}|_S$. This is the statement that there exists $C\ge0$ depending on $d,S,K$ but not on the targets, such that for every pair of probability measures $\mu,\nu$ giving full mass to $K$ there are Borel transports $T_\mu,T_\nu$ from $\sigma$ to the respective targets. Each graph plan $(\mathrm{id},T)_\#\sigma$ minimizes $\int\|x-y\|^2\,d\pi$ over all corresponding probability couplings and is the unique minimizing plan, and that

$$\left(\int\|T_\mu-T_\nu\|^2\,d\sigma\right)^{1/2}\le C\,W_2(\mu,\nu)^{1/3},$$

where $W_2$ is the square root of the infimum of the quadratic cost over couplings of the targets. Uniqueness of plans is not pointwise uniqueness of Borel representatives.

Delalande and Mérigot (2023) proved Hölder stability estimates for Brenier maps under variations of the target measure, and wrote: "We do not know whether the Hölder exponents in this theorem are optimal." A proof of the statement here has been claimed in an OpenAI preprint, "Sharp One-Third Stability of Brenier Maps" (25 September 2026).

## Depends on

- [Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein.md), in the finite-cost quadratic specialization.

## Proof depends on

- [Brenier's theorem](brenier.md).

## Expansion

The [variance comparison](brenier-primal-dual-variance-comparison.md) transfers the [dual variance bound](brenier-dual-potential-variance-bound.md) to the primal potentials, giving [stability of the centered potentials in terms of the first Wasserstein distance](brenier-potential-variance-wasserstein-bound.md). What remains is an estimate for the gradients themselves with the stated exponent $1/3$ in $W_2$.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Problem358.one_third_stability` in the challenge file [lean/ComparatorChallenges/Brenier.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Brenier.lean), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Brenier.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/374.md)
- A. Delalande and Q. Mérigot, *Quantitative stability of optimal transport maps under variations of the target measure*, Duke Mathematical Journal 172 (2023), no. 17, <https://doi.org/10.1215/00127094-2022-0106>: Section 1; read in the authors' deposit, <https://hal.science/hal-03164147v2>.
- OpenAI, *Sharp One-Third Stability of Brenier Maps* (25 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-One-Third-Stability-of-Brenier-Maps-September-25-2026/article.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
