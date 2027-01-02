# Exponential deficit bound for perfect-matching entropy

The following is claimed in the openai/math matching-entropy formal development (revision 3344da59).

Let $G$ be a finite loopless multigraph with $2m$ vertices, where $m$ is a positive integer. Assume $G$ has a perfect matching. Each edge has its own label, even when two edges have the same endpoints. Let $y$ lie in the convex hull of the indicator vectors of perfect matchings, and put $F(y)=-\sum_e y_e\log y_e$. Let $H(y)$ be the supremum of $-\sum_M p_M\log p_M$ over probability laws on perfect matchings satisfying $\sum_{M\ni e}p_M=y_e$ for every edge label $e$. With natural logarithms and $0\log 0=0$,

$$
F(y)-H(y)\le 8m\bigl(1-\exp(-F(y)/m)\bigr).
$$

## Depends on

- [Edges incident to a vertex](../../../graph-families-and-operations/finite-multigraphs/incident.md)
- [Labelled Perfect Matching Polytope](../labelled-perfect-matching-polytope.md)

## Proof depends on

- [An entropy-maximizing law at fixed matching marginals](maximizing-law.md)
- [Attainment of the maximum barrier deficit](maximum-barrier-deficit.md)
- [Positive semidefiniteness and trace of the normalized matching covariance](covariance-trace.md)
- [A face-codimension lower bound on covariance rank](covariance-rank.md)
- [Second variation at a barrier-deficit maximizer](second-variation.md)

## Sources

- [Claimed statement: `OAI.MatchingEntropy.entropy_main` and its definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatchingEntropy.lean#L11-L63); [claimed proof of `entropy_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Main.lean#L84-L130).
- [Small-entropy and support bounds](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Main.lean#L24-L82); [spectral rank bound and contradiction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Covariance.lean#L154-L210).
- [Formalization scope and comparator index](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/113.md#L14-L27).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
