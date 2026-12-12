# Critical-width Gaussian row replacement bound

There are absolute $K>0$ and $d_0$ such that for every integer $d\ge d_0$ the following holds. Put $m=\lfloor d/10\rfloor$ and $r=\lfloor d/2\rfloor-\lfloor d/10\rfloor$. Let $P$ be a probability law of $(S,W,X)$ with $S$ uniform on the Euclidean unit sphere in $\mathbb R^d$, $W$ countable with measurable singletons, and $X$ consisting of $m$ real rows. Suppose $(S,X)$ has product law $\sigma_d\otimes\gamma_m$, where $\gamma_m$ is the law of $m$ independent standard Gaussian rows, and assume $H(W)\le d^2$, where $H(W)=\sum_{w:p_w>0}-p_w\log p_w$ in nats for $p_w=P(W=w)$. The joint $(S,W,X)$ law may still couple the rows to the message.

Use the [actual and fresh experiments](common-row-label-marginal.md) at these widths: the actual rows are $G=(X,Z)$ with $r$ fresh rows independent of the whole original law; the fully fresh rows have law $\gamma_{m+r}$ independent of $(S,W)$. Each experiment conditions on its own $(G,GS)$. Writing $J(Q)=I_Q(S;W\mid G,GS)$ for the KL divergence of the reordered joint law from the composition-product of the row-label marginal and the two conditional marginal kernels, we have

$$
J(Q_{\rm f})\le J(Q_{\rm a})+Kd.
$$

The information comparison is in the extended nonnegative reals. It is an inequality for exposed information, not a consequence simply of equality of the labels' marginal laws.

## Depends on

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md).
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md).
- [Common row-label marginal of actual and fresh Gaussian rows](common-row-label-marginal.md).

## Proof depends on

- [Gaussian row information comparison after removing a refinement](gaussian-row-information-after-removing-refinement.md).
- [Linear entropy cost at the critical Gaussian row width](linear-entropy-cost-at-critical-width.md).

## Proof

With $q=m$, the truncated widths satisfy the hypotheses of the comparison after removing the refinement. It gives the cost bound with $I\le H(W)$ and finite actual and fresh exposed informations. Substitute $H(W)\le d^2$ into the width and entropy estimate to bound the real-valued cost by $1000d$ for $d\ge100$. Since both informations are finite and nonnegative, the real inequality gives the stated extended nonnegative inequality. The checked proof uses $K=1000$ and $d_0=100$.

## Sources

- OpenAI, [`OAI.CurrentProjection.criticalComparisonMain`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L197-L226), the [exact target](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.lean#L237-L244), and the [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.json). The [GaussianReplacement certificate](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L6776-L6806) records acceptance by both kernels for the release challenge. The [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md) and [accompanying manuscript](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf) are background; the checked result supplies the statement here.
