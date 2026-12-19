# Gaussian row replacement at width ⌊d/3⌋

Let $d\ge100$, put $m=\lfloor d/10\rfloor$ and $k=\lfloor d/3\rfloor$, and let $W$ be a finite set whose singletons are measurable. Let $P$ be a probability law of a triple $(S,W,X)$ on $S^{d-1}\times W\times(\mathbb R^d)^m$, where $S^{d-1}\subset\mathbb R^d$ is the unit sphere, such that

- the pair $(S,X)$ has law $\sigma\otimes\gamma_m$, where $\sigma$ is the uniform probability on $S^{d-1}$ and $\gamma_m$ is the law of $m$ independent standard Gaussian rows in $\mathbb R^d$;
- the Shannon entropy of $W$, in nats, is at most $d^2$.

The message $W$ may depend on the rows $X$. Let $Z$ be $k-m$ further independent standard Gaussian rows, independent of $(S,W,X)$, and let $(X,Z)$ be the $k$-row array that lists the rows of $X$ and then those of $Z$. Then

$$
I_k(P_{S,W})\le I(S;W\mid (X,Z),(X,Z)S)+1000\,d .
$$

Here $P_{S,W}$ is the law of $(S,W)$, $I_k(P_{S,W})$ is its [fresh exposed information](../conditional-information-from-marginal-kernels.md) at width $k$, that is $I(S;W\mid G,GS)$ for $k$ independent standard Gaussian rows $G$ independent of $(S,W)$, and the right side is the exposed information of the law of $(S,W,(X,Z))$. Labels are exact, $GS=(\langle G_i,S\rangle)_i$, and both sides take values in $[0,\infty]$.

**Conventions.** Both arrays have width $k$. The first $m$ rows of the actual array are the rows $X$ on which $W$ may depend, while the fresh array is independent of $(S,W)$. The constants $100$ and $1000$ are those of the source.

## Depends on

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

A comparison of fresh and actual exposed information for general admissible row counts, and bounds for the entropy terms it leaves when the message entropy is at most $d^2$.

## Expansion

The source proof (lines 31–72 of `FiberBlock.lean`) applies the development's general comparison `critical_unrefined_comparison` (`Comparison.lean`, lines 106–154) to the row counts $(m,\,k-m,\,m)$. For admissible counts $(m,r,q)$, that is $m,r,q\ge1$, $m+r<d-1$ and $q\le r$, the same signal–row hypothesis and a countable message of finite entropy, that comparison shows that both exposed informations at width $m+r$ are finite and bounds the fresh one by the actual one plus the conditional row information divided by $q$, twice the entropy of a critical refinement label, $1+18d+5(m+r)$, and the logarithm of one plus the entropy of the refined message. The proof then bounds these terms with `criticalSignal_entropy` (`Posterior.lean`, lines 130–142), `critical_entropy_scalars` (`Comparison.lean`, lines 156–177) and `rowInformation_le_entropy` (`Entropy.lean`, lines 215–237). The proof of [Gaussian row replacement at the critical block width](../critical-row-replacement.md), `criticalComparisonMain` (`Comparison.lean`, lines 197–226), uses the same lemmas at width $\lfloor d/2\rfloor$. A good expansion states the general comparison once, with its admissibility conditions and error terms, and makes it a prerequisite of both pages.

## Sources

- [Named Lean lemma `OAI.CurrentProjection.fiber_comparison`, `FiberBlock.lean`, lines 31–72](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/FiberBlock.lean#L31-L72), in the formal development in the openai/math repository at commit 3344da59. It is used in the proof of `OAI.CurrentProjection.fiberBlockMain` (lines 74–94), which the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.json) names; it is not a separate comparator theorem. Public record (development at commit fd4aeeb2, GaussianReplacement row): <https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json>.
- [The development's general comparison `critical_unrefined_comparison`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L106-L154), [its entropy scalars](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L156-L177), [`criticalSignal_entropy`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Posterior.lean#L130-L142) and [`rowInformation_le_entropy`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L215-L237), at the same commit.
- [Pinned definitions of exposed information and the actual experiment](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L220-L235)
