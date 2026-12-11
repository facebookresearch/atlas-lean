# Data processing through a Gaussian block

Let $d\ge1$, $m$ and $r$ be natural numbers ($m$ or $r$ may be zero), let $U$ and $V$ be nonempty standard Borel spaces, and let $S^{d-1}\subset\mathbb R^d$ be the unit sphere. Let $P$ be a probability law of a pair $(S,U)$ on $S^{d-1}\times U$, and let $\kappa$ be a Markov kernel from $U\times(\mathbb R^d)^m\times\mathbb R^m$ to $V$. Draw $m$ independent standard Gaussian rows $X=(X_1,\dots,X_m)$ in $\mathbb R^d$, independent of $(S,U)$; then draw $V$ from $\kappa(U,X,XS)$, where $XS=(\langle X_i,S\rangle)_{i\le m}$; then draw $r$ independent standard Gaussian rows $Z$, independent of $(S,V,X)$. Let $(X,Z)$ be the $(m+r)$-row array that lists the rows of $X$ and then those of $Z$. Then

$$
I(S;V\mid (X,Z),(X,Z)S)\le I_{m+r}(P).
$$

The left side is the [exposed information](../conditional-information-from-marginal-kernels.md) of the law of $(S,V,(X,Z))$, with exact labels. The right side is the fresh exposed information of $P$ at width $m+r$: the conditional information $I(S;U\mid G,GS)$ for $m+r$ independent standard Gaussian rows $G$, independent of $(S,U)\sim P$, with exact labels $GS$. Both sides take values in $[0,\infty]$, and the law of $S$ is arbitrary.

## Depends on

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

- [Processing one coordinate by a kernel cannot raise conditional mutual information](../../../../InformationTheory/entropy-and-mutual-information/measure-theoretic-conditional-mutual-information/conditional-mutual-information-processed-le.md)

## Sources

- [Named Lean lemma `OAI.CurrentProjection.block_exposed_le_fresh`, `Telescopes.lean`, lines 416–426](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Telescopes.lean#L416-L426), in the formal development in the openai/math repository at commit 3344da59, and the [identification of the processed law](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Telescopes.lean#L382-L414) that its proof uses. It is used in the proofs of `OAI.CurrentProjection.fiberBlockMain` ([`FiberBlock.lean`, line 90](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/FiberBlock.lean#L90)) and `OAI.CurrentProjection.hybridBlockMain` ([`Hybrid.lean`, line 60](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Hybrid.lean#L60)), which the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.json) names; it is not a separate comparator theorem. Public record (development at commit fd4aeeb2, GaussianReplacement row): <https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json>.
- [Pinned definitions of the block law and fresh exposed information](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L265-L305), and of [the law of the signal, outgoing state and block rows](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Telescopes.lean#L322-L325).
