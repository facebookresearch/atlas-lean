# The h-index of a citation corpus

The h-index is a threshold, not an average. For two target works, four citations split as **(4, 0)** give index one; the same four split as **(2, 2)** give index two.

**Definition.** Let $P$ be a finite target corpus and let $E$ be a finite set of ordered pairs of works, from citing to cited. The count of a target is the number of pairs in $E$ that end at it, so each distinct citing work counts once. The **corpus h-index** of $P$ is the largest integer $k$ from zero through the number of targets such that at least $k$ distinct targets each have count at least $k$. Zero always qualifies, including for an empty corpus. The target works need not share a creator.

The set $E$ is arbitrary here, and a pair from a work to itself counts if $E$ has it. The [citation pairs](citation-pairs.md) that reference rows support leave self-links out. For them, [the threshold on reference rows](h-index-threshold-on-reference-rows.md) states the criterion with the [distinct citing-work counts](citation-counts.md).

## How to read the threshold

Sort the counts from largest to smallest and number the positions starting at one. By the [rank test](rank-test-for-the-corpus-h-index.md), the index is the last position at which the count is at least the position, or zero if there is none. For **(5, 1, 1)** the second work does not reach two; for **(2, 2, 0)** the first two both reach two. The indices are one and two respectively, even though the first list has more citations in total.

This applies the H-operator to one finite family: the incoming counts at the target works. Compare the [network coreness construction](../../../Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/coreness-centrality-of-epidemic-spreaders/h-index-iteration-converges-to-coreness.md), which instead iterates that operator on neighbors' values in an undirected graph. No iteration or coreness assumption is involved here.

## Sources

- J. E. Hirsch, [*An index to quantify an individual's scientific research output*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1283832/), p. 16569, definition paragraph and discussion before Eq. (1). Here the input is a corpus of works rather than an individual's publication list.
- A. Quesada, [*Monotonicity and the Hirsch index*](https://sci2s.ugr.es/sites/default/files/files/TematicWebSites/hindex/Quesada2009.pdf), §2, Definition 2.2 (sorted counts and the empty list).
