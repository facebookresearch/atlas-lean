# Claimed subpolynomial upper bound for log-concave sampling

OpenAI's preprint of 26 September 2026 is cited for the following claim (Theorem 8.5). The source is a preprint; no published version is listed.

Let $Q(d)$ be the least deterministic query budget for sampling the Gibbs law of any admissible $V$ on $\mathbb R^d$: $V$ is $C^2$, $V(0)=0$, $\nabla V(0)=0$, and $I\preceq\nabla^2 V\preceq 2I$ everywhere. Set $Q(d)=+\infty$ if no finite budget works. For every real $\eta>0$ there is a finite constant $C_\eta$, independent of $d$ and $V$, such that

$$
Q(d)\le C_\eta d^\eta\qquad(d\ge 2).
$$

For each dimension, one measurable randomized algorithm works for every such $V$. It chooses exact value-and-gradient queries adaptively and obeys the budget on **every** execution, not just in expectation. If $P_V$ is its output law and $\pi_V$ has density $e^{-V}/Z_V$, then $\sup_B |P_V(B)-\pi_V(B)|\le 1/10$, where $B$ ranges over all measurable events. The bound counts oracle queries, not arithmetic or bit operations.

## Depends on

- [Adaptive value-and-gradient sampling of a normalized Gibbs law](first-order-sampling-model.md)

## Proof depends on

- [Statement on positivity and finiteness of the Gibbs partition function](gibbs-partition-positive-finite.md)

## Sources

- OpenAI, [*Subpolynomial query complexity for well-conditioned log-concave sampling*, Theorem 8.5, p. 47](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/article.pdf#page=47).
- OpenAI, [`source_subpolynomial_upper`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/LogConcave/Main.lean#L28-L52), the first clause of the [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LogConcaveQuery.lean#L63-L85).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
