# Gaussian row information comparison after removing a refinement

Use the [actual and fresh experiments](common-row-label-marginal.md) with $\nu=\sigma_d$, the uniform probability measure on the sphere. Let $m,r,q\ge1$ be integers with $m+r<d-1$ and $q\le r$. The original message $W$ is countable with measurable singletons and finite entropy $H=H(W)$. For a countable variable $V$, $H(V)=\sum_{v:p_v>0}-p_v\log p_v$ in nats, where $p_v=\mathbb P(V=v)$. Put $I=D(P\Vert P_{S,W}\otimes\gamma_m)$, and let $J_{\rm a}$ and $J_{\rm f}$ denote $I_Q(S;W\mid G,GS)$ in the actual and fresh laws respectively, defined by the conditional KL reference from the two conditional marginal kernels.

Then $J_{\rm a}$ and $J_{\rm f}$ are finite, and there is a measurable deterministic refinement $e=e(S,W)$ taking values in $\mathbb N\times\mathbb Z$. Write $E=H(e)$, $L=H(W,e)$ for its finite entropy and the finite entropy after appending it. With $\ell=m+r$ we have

$$
0\le I\le H,\qquad E\le1+2\log\bigl(20(d+1+H)+1\bigr),\qquad L\le H+E,
$$

and, on the finite real values,

$$
J_{\rm f}\le J_{\rm a}+\frac{I}{q}+2E+1+18d+5\ell+\log(1+L).
$$

Here $J_{\rm a}$ and $J_{\rm f}$ use the original message, not the refined message. The entropy in the last logarithm is the refined *joint message* entropy, not just $E$.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md).
- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md).
- [Common row-label marginal of actual and fresh Gaussian rows](common-row-label-marginal.md).

## Proof depends on

- [Smoothed and exact Gaussian density bounds with actual rows](../actual-row-smoothed-and-exact-bounds.md).
- [Row relative entropy under deterministic message refinement](../../../linear-models-multivariate/gaussian-row-kl-message-refinement.md).

## Proof

Use the refinement given by the posterior covering index and mass level. Its entropy estimate bounds $E$ and then $L$ by $H+E$. Because $L$ is finite, the deterministic refinement theorem applies: appending $e(S,W)$ does not change the product-reference row KL. The comparison for the refined experiments uses logarithmic density bounds under the actual law and the fully fresh law with the same signal–message marginal. It gives the displayed information error with one $E$ in place of $2E$. Forgetting the refinement can only decrease fresh exposed information, while appending it increases actual exposed information by at most $E$. This gives the second $E$ and compares the original messages. The original product-reference row KL is finite and at most $H$ by the row-information entropy bound; the exposed informations of the original laws are finite by the conditional information decomposition for a countable finite-entropy message.

## Expansion

Separate existence and measurability of the posterior covering index and mass level from the entropy estimate for that pair. Isolate the posterior projection absolute-continuity input and the actual/fresh log-density comparison, including finiteness before taking real differences. State the measure-level conditional data-processing and entropy-cost steps for dropping or adjoining the refinement. The actual-row density estimate is an input; this page does not replace or generalize it to coupled signal–row marginals.

## Sources

- OpenAI, [`critical_refined_comparison` and `critical_unrefined_comparison`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L62-L152), [`criticalSignal_entropy`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Posterior.lean#L130-L142), and [the conditional data-processing and refinement-cost steps](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Refinement.lean#L124-L162).
- OpenAI, [the choice and measurability of the refinement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/CriticalEntropy.lean#L13-L25) and [`rowInformation_le_entropy`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L215-L237), applied in [`criticalComparisonMain`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L197-L226).
