# One-level replacement with an explicit message-entropy penalty

There are absolute constants $C>0$ and $d_0\in\mathbb N$ such that the following holds for every natural number $d\ge d_0$. Write $\sigma_d$ for the uniform probability law on the unit sphere $\mathbb S^{d-1}\subset\mathbb R^d$ and $\gamma_k$ for the law of $k$ independent standard Gaussian vectors of $\mathbb R^d$, and put $k=\lfloor d/32\rfloor$ and $n=\lfloor d/4\rfloor$. Let $\mathcal U$ be a finite measurable space with measurable singletons, and let $P$ be a probability law of a triple $(S,W,X)$ of a signal $S\in\mathbb S^{d-1}$, a message $W\in\mathcal U$ and a row array $X=(X_1,\dots,X_k)\in(\mathbb R^d)^k$ such that $(S,X)$ has law $\sigma_d\otimes\gamma_k$. The message may depend on $(S,X)$ in any way.

- In the actual experiment, append $n-k$ further rows $Z$ with law $\gamma_{n-k}$, independent of $(S,W,X)$, and observe the array $G=(X,Z)$ of $n$ rows.
- In the fresh experiment, keep the law of $(S,W)$ and observe an array $G$ of $n$ rows with law $\gamma_n$, independent of $(S,W)$.

Let $J_{\mathrm{actual}}$ and $J_{\mathrm{fresh}}$ be the [exposed information](../conditional-information-from-marginal-kernels.md) $I(S;W\mid G,GS)$ of the two laws, and let $H(W)=\sum_{w}\pi(\{w\})\log\frac{1}{\pi(\{w\})}$ be the Shannon entropy in nats of the law $\pi$ of $W$, the sum running over the messages of positive mass. Then, in $[0,\infty]$,

$$
J_{\mathrm{fresh}}\le J_{\mathrm{actual}}+C\Big[d+\log\big(1+d+H(W)\big)+\frac{H(W)}{d}\Big].
$$

No bound on $H(W)$ is assumed.

**Conventions.** $GS=(\langle G_i,S\rangle)_i$ are the exact labels of the observed rows. The exposed information is the conditional relative entropy of the linked definition, not a finite-PMF mutual information. The penalty is a nonnegative real number, compared in the extended nonnegative reals.

## Depends on

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Shannon entropy of a distribution (finite alphabet, in nats)](../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/shannon-entropy.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Replacement bound with a critical-refinement penalty](replacement-with-a-critical-refinement-penalty.md)
- [Entropy of the critical label](critical-refinement-entropy.md)
- [Row relative entropy is at most the message entropy](row-relative-entropy-at-most-message-entropy.md)

The proof also uses positive-dimensional sphere probability (`uniformSphere_probability_of_pos`), the signal marginal from independence (`signal_marginal_of_independence`), finiteness of the finite message's entropy, and the `level_entropy_scalars` and `oneLevel_dimensions` estimates. Their source locators are below.

## Sources

- [Lean proof: `OAI.CurrentProjection.oneLevelComparisonMain`, `Comparison.lean`, lines 286–322](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L286-L322), proving `OneLevelComparisonMain`, [lines 233–241](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L233-L241), openai/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
- Supporting facts in the same source: [`uniformSphere_probability_of_pos`, `Comparison.lean`, lines 185–194](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L185-L194); [`signal_marginal_of_independence`, `Posterior.lean`, lines 551–561](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Posterior.lean#L551-L561); [finiteness of finite-message entropy, `Comparison.lean`, lines 289–295](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L289-L295); [`level_entropy_scalars`, lines 252–269](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L252-L269); and [`oneLevel_dimensions`, lines 271–275](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L271-L275).
- [Shannon entropy in the source: `shannonEntropy`, `Entropy.lean`, lines 133–134](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L133-L134).
- [Comparator configuration `GaussianReplacement.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.json), [statement type, lines 246–254](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L246-L254), and [challenge declaration, lines 505–507](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L505-L507).
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md)
- [Accompanying manuscript: Replacing Gaussian observations in memory-constrained inference](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), an unrefereed preprint dated September 27, 2026: Section 5.1, Proposition 5.3 (one-level auxiliary-row comparison), pp. 19–20.
