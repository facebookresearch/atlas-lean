# Entropy of the critical label

Let $d,\ell$ be natural numbers with $\ell<d-1$, write $\sigma_d$ for the uniform probability law on the unit sphere $\mathbb S^{d-1}\subset\mathbb R^d$, and let $\mathcal W$ be a countable measurable space with measurable singletons. Let $P$ be a probability law of a signal–message pair $(S,W)\in\mathbb S^{d-1}\times\mathcal W$ such that $S$ has law $\sigma_d$ and the Shannon entropy in nats $H(W)=\sum_{w:\,\pi(\{w\})>0}\pi(\{w\})\log\frac1{\pi(\{w\})}$ of the law $\pi$ of $W$ is finite. This is a sum in $[0,\infty]$, with zero contribution from zero-mass messages. Let $E=e(S,W)$ be the [critical label](critical-refinement.md) of $P$ with exponent $\ell$, and $W'=(W,E)$ the refined message. Then the entropies $H(E)$ and $H(W')$, defined by the same formula for the laws of $E$ and $W'$, are finite, and in real values

$$
H(E)\le1+2\log\big(20\,(d+1+H(W))+1\big),\qquad H(W')\le H(W)+H(E).
$$

## Depends on

- [Critical refinement of a signal–message law](critical-refinement.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

The two bounds still to be stated on pages, named under Expansion.

## Expansion

The source's proof, [`Posterior.lean`, lines 130–142](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Posterior.lean#L130-L142), combines two results, each still to be stated on a page:

- the bound on $H(E)$, `criticalRefinement_entropy`, [`CriticalEntropy.lean`, lines 76–115](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalEntropy.lean#L76-L115), whose proof uses the size bound on the label of `criticalRefinement_size`, [lines 38–74](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/CriticalEntropy.lean#L38-L74);
- for any measurable function $e$ of the signal and the message into a countable space with measurable singletons, the entropy of the refined message $(W,e(S,W))$ is at most $H(W)+H(e(S,W))$ when both are finite: `refinement_entropy_and_loss`, [`Refinement.lean`, lines 361–399](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Refinement.lean#L361-L399).

## Sources

- [Countable message entropy: `shannonEntropy`, `Entropy.lean`, lines 133–134](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L133-L134).
- [Lean proof: `OAI.CurrentProjection.criticalSignal_entropy`, `Posterior.lean`, lines 130–142](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Posterior.lean#L130-L142), openai/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
