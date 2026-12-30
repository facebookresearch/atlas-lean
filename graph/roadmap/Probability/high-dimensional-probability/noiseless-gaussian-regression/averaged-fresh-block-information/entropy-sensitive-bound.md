# Entropy-sensitive bound on averaged fresh information

There are an absolute constant $C>0$ and a natural number $d_0$ such that the following holds for each natural $d\ge d_0$ and each natural $1\le m\le\lfloor d/8\rfloor$. Let the incoming and outgoing state spaces be finite measurable spaces with measurable singletons. Take a probability law $P$ of $(S,U)$ in which $S$ is uniform on the unit sphere in $\mathbb R^d$ and $U$ is the incoming state. Independently of $(S,U)$, draw $m$ independent standard Gaussian rows $X$ in $\mathbb R^d$. Use any Markov transition kernel of $(U,X,XS)$ to draw the outgoing state $V$, where $XS$ is the vector of exact labels. Let $Q$ be the resulting law of $(S,V)$.

For a signal–state law $R$, let $I_k(R)$ be the [fresh exposed information](../conditional-information-from-marginal-kernels.md) at width $k$: adjoin a $k$-row standard Gaussian array $G$ independently of the signal and state, and take the conditional mutual information between the signal and state given $(G,GS)$. Set $a=\lceil d/4\rceil$, $b=\lfloor d/2\rfloor$ and $J=b-a+1$. Define

$$
\overline I(R)=\frac{1}{J}\sum_{k=a}^{b}\bigl(I_k(R)\bigr)_{\mathbb R},
\qquad \Delta\overline I=\overline I(Q)-\overline I(P),
$$

where the subscript is the total real projection from the extended nonnegative reals (it sends $+\infty$ to $0$). The interval includes both endpoints. If $B\ge0$ and the Shannon entropy of $V$ in nats is at most $B$, then

$$
\Delta\overline I\le C m+\frac{m}{J}\left(C+\frac{B}{\lfloor d/8\rfloor}\right)+\frac{B}{\lfloor d/32\rfloor}.
$$

Here Shannon entropy is $-\sum_v p_v\log p_v$ for the probabilities $p_v$ of the outgoing state, with a zero-probability term set to zero. The dimensions inside the denominators are first rounded in the naturals, then viewed as real numbers.

## Depends on

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

The width-uniform comparison between consecutive hybrids for the same outgoing state, the sum of conditional row divergence costs bounded by the outgoing entropy, the endpoint fresh-entropy slope bounds, and conditional data processing for the common block transition law with the entire actual block exposed.

## Expansion

State the one-row replacement inequality with the common fresh measurements and the outgoing state fixed, the row divergence budget and the two endpoints of the width telescope. Connect the hybrid with every actual block row exposed to the incoming-state experiment by conditional data processing for the same kernel. Use the precise rounded dimensions and do not substitute the different fixed-width or entropy-restricted replacement comparisons.

## Remarks

- [Claimed statement: `OAI.CurrentProjection.hybridBlockMain` in `GaussianReplacement.lean`, lines 511–513](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L511-L513).

## Sources

- OpenAI, [*Replacing Gaussian observations in memory-constrained inference*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), September 27, 2026, §6, p. 25, Eqs. (59)–(61) and Proposition 6.1, first bound. The unrefereed manuscript locates the comparison steps in Lemmas 6.2–6.6 (pp. 25–33) and §6.5 (pp. 33–34).
- [Fixed-release statement of `HybridBlockMain`, first conjunct](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.lean#L319-L333); [block law and fresh-width average, lines 265–317](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.lean#L265-L317); [solution declaration `OAI.CurrentProjection.hybridBlockMain`, lines 97–118](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Hybrid.lean#L97-L118) ([same lines at the receipt's release](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Hybrid.lean#L97-L118)).
- [Comparator target list](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.json#L1-L24); [GaussianReplacement kernel receipt](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json); [run entry](https://wcook04.github.io/plectis-atlas/families/140.html#run-cert-machine-GaussianReplacement).
- [Scope of the source formalization, lines 30–32](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md#L30-L32).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
