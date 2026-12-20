# Replacement bound with a critical-refinement penalty

Let $d,m,r,q$ be natural numbers with $m\ge1$, $r\ge1$, $q\ge1$, $r\ge q$ and $m+r<d-1$, and put $\ell=m+r$. Write $\sigma_d$ for the uniform probability law on the unit sphere $\mathbb S^{d-1}\subset\mathbb R^d$ and $\gamma_k$ for the law of $k$ independent standard Gaussian vectors of $\mathbb R^d$. Let $\mathcal W$ be a nonempty countable measurable space with measurable singletons, and let $P$ be a probability law of a triple $(S,W,X)$ of a signal $S\in\mathbb S^{d-1}$, a message $W\in\mathcal W$ and a row array $X\in(\mathbb R^d)^m$ such that $(S,X)$ has law $\sigma_d\otimes\gamma_m$ and the Shannon entropy in nats $H(W)=\sum_{w:\,\pi(\{w\})>0}\pi(\{w\})\log\frac1{\pi(\{w\})}$ of the law $\pi$ of $W$ is finite. The sum is taken in $[0,\infty]$, with zero contribution from zero-mass messages. Let $E=e(S,W)\in\mathbb N\times\mathbb Z$ be the [critical label](critical-refinement.md) with exponent $\ell$ of the law of $(S,W)$, and $W'=(W,E)$ the refined message.

Let $J_{\mathrm{actual}}$ be the [exposed information](../conditional-information-from-marginal-kernels.md) $I(S;W\mid G,GS)$ of the law of $(S,W,G)$ with $G=(X,Z)$, where $Z$ has law $\gamma_r$ and is independent of $(S,W,X)$. Let $J_{\mathrm{fresh}}$ be the exposed information of the law of $(S,W)$ times $\gamma_\ell$, that is, with $\ell$ rows independent of $(S,W)$. Then $J_{\mathrm{actual}}$ and $J_{\mathrm{fresh}}$ are finite, and

$$
J_{\mathrm{fresh}}\le J_{\mathrm{actual}}+\frac{D\big(P\,\big\|\,P_{S,W}\otimes\gamma_m\big)}{q}+2H(E)+1+18d+5\ell+\log\big(1+H(W')\big).
$$

Here $D(P\,\|\,P_{S,W}\otimes\gamma_m)$ is the [relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) of $P$ with respect to its signal–message marginal times $\gamma_m$, the row relative entropy, and $H(E)$ and $H(W')$ use the same entropy formula for the laws of $E$ and $W'$.

**Conventions.** The row relative entropy, $H(E)$ and $H(W')$ enter through their real values, in which an infinite value counts as $0$. $GS=(\langle G_i,S\rangle)_i$ are the exact labels of the observed rows.

## Depends on

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Critical refinement of a signal–message law](critical-refinement.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Entropy of the critical label](critical-refinement-entropy.md)
- [Row relative entropy under deterministic message refinement](../../../linear-models-multivariate/gaussian-row-kl-message-refinement.md)

The source invokes `rowInformation_refinement` in `Comparison.lean`, lines 127–131. The linked page covers its use for Gaussian rows and the finite-entropy refined message.

## Expansion

The source's proof, [`Comparison.lean`, lines 106–152](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L106-L152), uses these further results, each still to be stated on a page:

- the same bound for the critically refined law, with $H(E)$ in place of $2H(E)$ and the refined message in both experiments: `critical_refined_comparison`, [`Comparison.lean`, lines 62–104](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L62-L104);
- exposed information is finite when the message entropy is finite: `exposedInformation_le_entropy`, [`Refinement.lean`, lines 124–134](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Refinement.lean#L124-L134);
- dropping the label from the message does not increase the exposed information: `exposedInformation_dropMessage`, [`Refinement.lean`, lines 136–152](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Refinement.lean#L136-L152);
- refining the message raises the exposed information by at most the entropy of the label: `exposedInformation_refinement_cost`, [`Refinement.lean`, lines 154–202](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Refinement.lean#L154-L202).

## Sources

- [Countable message entropy: `shannonEntropy`, `Entropy.lean`, lines 133–134](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L133-L134).
- [Lean proof: `OAI.CurrentProjection.critical_unrefined_comparison`, `Comparison.lean`, lines 106–152](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L106-L152), openai/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
- [General row-divergence invariance: `rowInformation_refinement`, `Entropy.lean`, lines 239–266](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L239-L266), invoked in [`Comparison.lean`, lines 127–131](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L127-L131).
- [Accompanying manuscript: Replacing Gaussian observations in memory-constrained inference](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), an unrefereed preprint dated September 27, 2026.
