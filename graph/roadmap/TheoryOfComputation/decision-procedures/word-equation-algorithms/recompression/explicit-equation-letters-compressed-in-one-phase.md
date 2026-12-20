# Compression of explicit equation letters in one phase

Consider a phase of `WordEqSat` starting with a word equation $U=V$ and a solution nonempty on its occurring variables. Let $n_v$ count variable occurrences in the input equation. Suppose block compression is implemented for the given solution and each pair compression is implemented for the solution obtained in the preceding step. The two partitions are of the alphabet present in the equation immediately after block compression.

There are choices of the partitions for which at least

$$
\frac{|U|+|V|-3n_v-4}{6}
$$

of the letters written in $U$ or $V$ take part in compression. This counts letters of the equation before the phase, not the net decrease in its length. Jeż counts three-letter segments within the explicit words between variable occurrences and at the ends of the two sides.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [One phase of recompression](phase.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Block compression after cutting variable boundaries](block-compression-after-cutting.md)
- [Pair compression for an alphabet partition](partition-pair-compression.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §3, Algorithm 7 and Claim 1, **second item**, with the explicit-word count in its proof.
