# Common row-label marginal of actual and fresh Gaussian rows

Let $d\ge1$ and let $P$ be a probability law of $(S,W,X)$, with $S$ in the unit sphere in $\mathbb R^d$ and $X$ an array of $m$ rows. Write $\gamma_k$ for the law of $k$ independent standard Gaussian rows in $\mathbb R^d$. Assume $P_{S,X}=\nu\otimes\gamma_m$ for a probability $\nu$ of $S$; do not assume that $P=P_{S,W}\otimes\gamma_m$.

For $r\ge0$ form two laws of $(S,W,G)$:

- The actual law $Q_{\rm a}$ is the pushforward of $P\otimes\gamma_r$ under $(s,w,x,z)\mapsto(s,w,(x,z))$, with row concatenation in that order.
- The fresh law $Q_{\rm f}$ is $P_{S,W}\otimes\gamma_{m+r}$.

Both have signal–message marginal $P_{S,W}$, and both have signal–row marginal $\nu\otimes\gamma_{m+r}$. In particular, the row-label pair $(G,GS)$ has the same law in the two experiments: the pushforward of $\nu\otimes\gamma_{m+r}$ by $(s,g)\mapsto(g,gs)$. This is an equality of marginals, not of the joint laws of $(S,W,G,GS)$ or their conditional kernels.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md).

## Proof depends on

- [Measurable join Rows](../measurable-join-rows.md).
- [Gaussian row rectangles](../rows-law-pi.md).
- [Measurable row Labels](../measurable-row-labels.md).

## Proof

For the actual law, forgetting $Z$ and then the rows gives $P_{S,W}$. Forgetting $W$ before concatenation instead gives $(\nu\otimes\gamma_m)\otimes\gamma_r$, and concatenation sends $\gamma_m\otimes\gamma_r$ to $\gamma_{m+r}$. For the fresh law both marginals follow directly from its product definition. The final equality applies the same measurable row-label map to that common signal–row marginal.

## Sources

- OpenAI, [`alignedExperiment_fst` and `alignedExperiment_independence`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Refinement.lean#L13-L33), and [`observedMessage_fst_of_independence`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Information.lean#L260-L274), used in the Gaussian replacement comparison.
