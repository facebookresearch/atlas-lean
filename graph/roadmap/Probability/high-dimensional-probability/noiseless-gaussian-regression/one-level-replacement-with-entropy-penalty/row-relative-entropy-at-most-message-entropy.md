# Row relative entropy is at most the message entropy

Let $\mathcal S$ be a measurable space, $\mathcal W$ a countable measurable space with measurable singletons, and $\mathcal X$ a nonempty standard Borel space. Let $P$ be a probability law of a triple $(S,W,X)\in\mathcal S\times\mathcal W\times\mathcal X$, and let $\nu$ and $\gamma$ be probability measures on $\mathcal S$ and $\mathcal X$ such that $(S,X)$ has law $\nu\otimes\gamma$. If the Shannon entropy in nats $H(W)=\sum_{w:\,\pi(\{w\})>0}\pi(\{w\})\log\frac1{\pi(\{w\})}$ of the law $\pi$ of $W$ is finite, then the [relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) of $P$ with respect to its signal–message marginal times $\gamma$ is finite. The entropy sum is in $[0,\infty]$ with zero contribution from zero-mass messages. In real values,

$$
D\big(P\,\big\|\,P_{S,W}\otimes\gamma\big)\le H(W).
$$

## Depends on

- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Chain rule for the relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)

## Expansion

The source's proof, [`Entropy.lean`, lines 215–237](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L215-L237), also uses a result still to be stated on a page: for a probability law of a pair $(A,W)$ with $W$ countable and of finite entropy, $D(P_{A,W}\,\|\,P_A\otimes P_W)$ is finite and at most $H(W)$, `countable_information_le_entropy`, [`Entropy.lean`, lines 142–172](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L142-L172).

## Sources

- [Countable message entropy: `shannonEntropy`, `Entropy.lean`, lines 133–134](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L133-L134).
- [Lean proof: `OAI.CurrentProjection.rowInformation_le_entropy`, `Entropy.lean`, lines 215–237](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L215-L237), with the row relative entropy `rowInformation` of [lines 211–213](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L211-L213), openai/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
