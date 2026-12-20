# SAT reduces to DIRECTED BANDWIDTH for rooted directed trees with maximum in-degree 1 and maximum out-degree at most 2

**SAT reduces to DIRECTED BANDWIDTH for rooted directed trees with maximum in-degree 1 and
maximum out-degree at most 2.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Garey, Graham, Johnson and Knuth (1978), Section 9, Theorem,
which states it for the reversed orientation (oriented trees: out-degree at most 1, no vertex of
in-degree greater than 2); reversing every arc and replacing $f$ by $|V| + 1 - f$, for a numbering
$f$ of the vertex set $V$, gives the stated form.
