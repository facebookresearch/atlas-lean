# Linear block bound under a quadratic entropy budget

There are an absolute constant $C'>0$ and a natural number $d_0$ such that the following holds for each natural $d\ge d_0$ and each natural $m$ with $1\le m\le\lfloor d/8\rfloor$. Let $S$ be uniform on the unit sphere in $\mathbb R^d$, and let $U$ have any joint law with $S$ on a finite state space with measurable singletons. Draw $m$ independent standard Gaussian rows $X$, independent of $(S,U)$, and use any Markov kernel of $(U,X,XS)$ to draw a state $V$ in a finite space with measurable singletons. The labels $XS$ are exact.

For $W=U,V$, write $I_k(S;W)$ for the [fresh exposed information](../conditional-information-from-marginal-kernels.md) in its own signal–state law: the conditional mutual information given the independent $k$-row Gaussian array $G$ and its exact labels $GS$. Let $\overline I(S;W)$ be the arithmetic mean of the total real projections of $I_k(S;W)$ over all integer widths from $\lceil d/4\rceil$ to $\lfloor d/2\rfloor$, inclusive. If $0\le B\le d^2$ and the Shannon entropy of $V$ in nats is at most $B$, then

$$
\overline I(S;V)-\overline I(S;U)\le C'd.
$$

The real projection sends $+\infty$ to zero before averaging; this is not a difference of extended informations. Entropy uses the natural logarithm, with the zero-probability summands taken to be zero. There is no entropy bound on the incoming state.

## Depends on

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

- [Entropy-sensitive bound on averaged fresh information](entropy-sensitive-bound.md)

## Sources

- OpenAI, [*Replacing Gaussian observations in memory-constrained inference*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), September 27, 2026, §6, p. 25, Proposition 6.1, second assertion; its rounded-width estimate is at the end of §6.5, p. 34. This is the accompanying unrefereed manuscript.
- [Fixed-release statement of `HybridBlockMain`, second conjunct](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.lean#L319-L333); [rounded-width estimate and named solution, lines 68–118](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Hybrid.lean#L68-L118) ([same lines at the receipt's release](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Hybrid.lean#L68-L118)).
- [Comparator target list](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.json#L1-L24); [GaussianReplacement kernel receipt](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json); [run entry](https://wcook04.github.io/plectis-atlas/families/140.html#run-cert-machine-GaussianReplacement).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
