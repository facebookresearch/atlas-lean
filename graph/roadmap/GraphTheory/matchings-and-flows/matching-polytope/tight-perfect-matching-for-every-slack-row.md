# A tight perfect matching for every slack row

Let $n$ be even. For every odd-cardinality vertex set $U\subseteq\{0,\ldots,n-1\}$, there is a perfect matching $M$ with

$$
\#\bigl(M\cap\delta(U)\bigr)=1,
$$

where $\delta(U)$ is the set of edges with exactly one endpoint in $U$. If moreover $n\ge4$, then for every edge $e$ of the complete graph $K_n$, there is a perfect matching $M$ with $e\notin M$.

Consequently, for even $n\ge4$, every row $i$ of the unshifted perfect-matching slack matrix has a perfect matching $M$ with $S_{iM}=0$, where $S_{iM}$ denotes the row-$i$, column-$M$ slack entry: an edge row is tight when its edge is absent, and an odd-cut row is tight when exactly one matching edge crosses the cut.

## Depends on

- [Perfect matching](perfect-matching.md)
- [Slack](slack.md)

## Proof outline

For an edge row, pair the vertices and, if the chosen pairing uses the prescribed edge, swap one endpoint with a third vertex. For an odd cut, pair all but one vertex on each side internally and pair the two remaining vertices across the cut.

## Sources

- OpenAI Math, commit [`3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6), [`OAI.PerfectMatchingPSD.edge_has_tight_matching`, `oddCut_has_tight_matching`, and `row_has_tight_matching`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingPSD/TightMatchings.lean#L12-L74), lemmas checked with `leanprover/lean4:v4.34.1` and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.
