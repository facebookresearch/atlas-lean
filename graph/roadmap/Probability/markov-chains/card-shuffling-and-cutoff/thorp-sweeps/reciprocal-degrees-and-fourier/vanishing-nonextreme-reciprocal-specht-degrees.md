# Vanishing reciprocal Specht degree sum away from a row and a column

For each positive integer $n$ and partition $\lambda\vdash n$, let $D_\lambda$ be the complex dimension of the span of the translates of the column-alternating base row tabloid of shape $\lambda$ under $S_n$. Write $\lambda_1$ and $\lambda'_1$ for the longest row and column lengths. Then

$$
\sum_{\substack{\lambda\vdash n\\ \lambda_1<n,\ \lambda'_1<n}}D_\lambda^{-1}\longrightarrow 0
\qquad(n\to\infty).
$$

## Remarks

Pointers to the OpenAI formalization: [Claimed statement: the `Tendsto exceptionalFirst atTop (nhds 0)` clause of `OAI.Thorp.Current.first_reciprocal_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpShuffle/FirstMain.lean#L13-L33); [Claimed statement: `ThorpFirstReciprocal` challenge](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpFirstReciprocal.lean#L185-L208), which uses a positive defect to filter shapes at natural-number sizes; [`exceptionalFirst_exact_nonrow_noncolumn`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpShuffle/ExceptionalShapes.lean#L52-L64) identifies the filter as excluding the single row and the single column.

## Depends on

- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)
- [Conjugate partition](../../../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/partition-conjugate.md)

## Proof depends on

- [Complex Specht modules classify the irreducible representations of a symmetric group](specht-modules-classify-complex-irreducibles.md)
- [Character of a representation](../../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [One-row and one-column Specht modules](specht-row-and-column-shapes.md)
- [Inverse-power sum of symmetric-group character degrees](symmetric-group-inverse-character-degrees.md)

## Expansion

The source's proof of Lemma 5.1 (p. 9) gives this: record the passage from the $s=1$ asymptotic to the restricted limit after excluding the trivial and sign characters. Distinguish the coincident one-row and one-column shapes at $n=1$ from the two distinct shapes at $n\ge 2$.

## Sources

- M. W. Liebeck and A. Shalev, *Fuchsian groups, coverings of Riemann surfaces, subgroup growth, random quotients and random walks*, *J. Algebra* 276 (2004), 552–601, [DOI](https://doi.org/10.1016/S0021-8693(03)00515-5). [Authors’ copy](https://www.ma.imperial.ac.uk/~mwl/fuchs.pdf#page=16), Theorem 2.6, proof (p. 16), for the estimate excluding the trivial and sign characters.
- OpenAI, [*Optimal-order mixing of the Thorp shuffle*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Optimal-order-mixing-of-the-Thorp-shuffle-September-26-2026/paper.pdf), September 26, 2026, Lemma 5.1, equation (5.1) (p. 9). The source is an unrefereed preprint.
- [Comparator and kernel record for `ThorpFirstReciprocal`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L15262)
