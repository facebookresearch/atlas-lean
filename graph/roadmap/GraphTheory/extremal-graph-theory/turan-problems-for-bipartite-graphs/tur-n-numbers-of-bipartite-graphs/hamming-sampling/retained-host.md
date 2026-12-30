# The retained bipartite Hamming host

For integers $j,r\ge 0$, take two copies of $Q_j=\{0,1\}^j$. A vertex is a pair $(b,x)$ of a side $b\in\{0,1\}$ and a word $x\in Q_j$. Join $(b,x)$ to $(b',y)$ precisely when $b\ne b'$ and their words differ in at most $r$ coordinates. For any subset $S$ of the tagged vertices, let $G_{j,r}(S)$ be the subgraph induced on $S$.

In the sampling construction each tagged vertex is retained independently with probability $p_j=2^{-\beta j}$. Both copies are sampled, even when their word labels agree: for any fixed set $A$ of tagged vertices, $\Pr(A\subseteq S)=p_j^{|A|}$. The radius used for the extremal bound is $r_j=\lfloor\tau j\rfloor$.

## Depends on

- [The entropy window for Hamming sampling](entropy-window.md)

## Sources

- Claimed by OpenAI (unrefereed): OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), version updated August 6, 2026, Chapter 10 ("Compactness and degeneracy conjectures for extremal numbers") (not read; unverified).
- Claimed statement: as adapted in this repository, the definitions `HammingWord`, `hammingHost`, `retainedHammingHost`, `hammingRetentionProbability` and `hammingRetentionMeasure`, the lemma `hammingRetentionMeasure_real_contains_finset` and the radius `manuscriptHammingRadius` of `MathlibExt/Combinatorics/ErdosProblem146.lean` at commit 27f7c26a (lines 2975, 6410-6418, 7204-7206, 5111-5112, 5245-5248, 5367-5373 and 8048-8049).
- [Binary words](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L12525-L12529)
- [Retention probability](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L14661-L14678)
- [Set Bernoulli law on both sides](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L14790-L14804)
- [Finite-set inclusion probability](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L14917-L14955)
- [Host adjacency](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15958-L15976)
- [Induced host](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16752-L16754)
- [Choice of radius](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17594-L17602)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
