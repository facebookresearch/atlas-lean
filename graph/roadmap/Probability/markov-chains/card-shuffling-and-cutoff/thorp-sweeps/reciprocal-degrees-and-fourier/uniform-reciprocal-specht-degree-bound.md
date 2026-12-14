# Uniform bound on reciprocal Specht degree sums

For each positive integer $n$ and partition $\lambda\vdash n$, let $D_\lambda$ be the complex dimension of the span of the translates of the column-alternating base row tabloid of shape $\lambda$ under $S_n$. The sequence

$$
A_n=\sum_{\lambda\vdash n}D_\lambda^{-1}\qquad(n\ge 1)
$$

is bounded above. With $C_1=\sup_{m\ge 1}A_m$, one has $A_n\le C_1$ for every $n\ge 1$.

## Remarks

Pointers to the OpenAI formalization: [Claimed statement: the boundedness and supremum clauses of `OAI.Thorp.Current.first_reciprocal_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpShuffle/FirstMain.lean#L13-L33); [Claimed statement: `ThorpFirstReciprocal` challenge](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpFirstReciprocal.lean#L185-L208), which defines the tabloid degree and `C1`, the real `sSup` over positive sizes.

## Depends on

- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)

## Proof depends on

- [Complex Specht modules classify the irreducible representations of a symmetric group](specht-modules-classify-complex-irreducibles.md)
- [Character of a representation](../../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Inverse-power sum of symmetric-group character degrees](symmetric-group-inverse-character-degrees.md)

## Expansion

The source's proof of Lemma 5.1 (p. 9) gives this: record the passage from the $s=1$ asymptotic to boundedness for all positive sizes, including the finitely many initial sizes. Derived here, not stated by the cited sources: record the supremum comparison.

## Sources

- M. W. Liebeck and A. Shalev, *Fuchsian groups, coverings of Riemann surfaces, subgroup growth, random quotients and random walks*, *J. Algebra* 276 (2004), 552–601, [DOI](https://doi.org/10.1016/S0021-8693(03)00515-5). [Authors’ copy](https://www.ma.imperial.ac.uk/~mwl/fuchs.pdf#page=16), Theorem 2.6 (p. 16), for the inverse-power asymptotic in character-degree form.
- OpenAI, [*Optimal-order mixing of the Thorp shuffle*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Optimal-order-mixing-of-the-Thorp-shuffle-September-26-2026/paper.pdf), September 26, 2026, Lemma 5.1, equation (5.1) (p. 9). The source is an unrefereed preprint.
- [Comparator and kernel record for `ThorpFirstReciprocal`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L15262)
