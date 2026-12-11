# Fiber information drift across a Gaussian block

There are a real number $K>0$ and a natural number $d_0$ with the following property. Let $d\ge d_0$, put $m=\lfloor d/10\rfloor$ and $k=\lfloor d/3\rfloor$, and let $U$ and $V$ be finite sets whose singletons are measurable. Let $P$ be a probability law of a pair $(S,U)$ on $S^{d-1}\times U$ whose signal marginal is the uniform probability $\sigma$ on the unit sphere $S^{d-1}\subset\mathbb R^d$, and let $\kappa$ be a Markov kernel from $U\times(\mathbb R^d)^m\times\mathbb R^m$ to $V$. Draw $m$ independent standard Gaussian rows $X=(X_1,\dots,X_m)$ in $\mathbb R^d$, independent of $(S,U)$, with exact labels $XS=(\langle X_i,S\rangle)_{i\le m}$; then draw $V$ from $\kappa(U,X,XS)$, and let $P'$ be the law of $(S,V)$. For every integer $N\ge1$ with $|V|\le N$ and $\log N\le d^2$,

$$
I_k(P')\le I_k(P)+Kd .
$$

Here, for a law $Q$ of a signal–state pair $(S,W)$, $I_k(Q)$ is the [fresh exposed information](../conditional-information-from-marginal-kernels.md) at width $k$: the conditional information $I(S;W\mid G,GS)$ for $k$ independent standard Gaussian rows $G$, independent of $(S,W)\sim Q$, with exact labels $GS$. Both sides take values in $[0,\infty]$, and $\log$ is the natural logarithm.

**Conventions.** Each side uses its own probe rows $G$, fresh and independent of that side's signal–state pair and separate from the $m$ rows $X$ that the transition reads. The width is the fixed $\lfloor d/3\rfloor$, not an average over widths. The alphabet bound is on the outgoing state $V$ alone, and the inequality is between extended nonnegative quantities, with no real projection.

## Depends on

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

- [Entropy is at most the logarithm of the alphabet size](../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)
- [Entropy in nats and entropy in bits](../../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md)
- [Gaussian row replacement at width ⌊d/3⌋](third-width-row-replacement.md)
- [Data processing through a Gaussian block](block-data-processing.md)

## Informally uses

- [The exact two-point law on Gaussian observation fibers](../spherical-fiber-two-point-measure.md)

## Sources

- [Named Lean theorem `OAI.CurrentProjection.fiberBlockMain`, `FiberBlock.lean`, lines 74–94](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/FiberBlock.lean#L74-L94), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.json). Public record (development at commit fd4aeeb2, GaussianReplacement row): <https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json>.
- [Claimed statement: `GaussianReplacement.lean`, lines 517–519](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L517-L519)
- [Pinned experiment definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L335-L344)
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md)
- [Accompanying manuscript: Replacing Gaussian observations in memory-constrained inference](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), Proposition 7.1 (p. 35), with the row counts $n=\lfloor d/10\rfloor$ and $k=\lfloor d/3\rfloor$ of display (89) (p. 34); its proof in §7.2 uses the two-point fiber measure of Lemma 7.2 (p. 37). Unrefereed preprint, cited as background.
