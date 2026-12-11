# Letters compressed in one recompression phase

Consider a phase of `WordEqSat` starting with a word equation $U=V$ and a solution $S$, nonempty on its occurring variables. Let $n_v$ be the number of variable occurrences in the input equation. Suppose the block compression is implemented for $S$, and each of the two pair compressions is implemented for the solution obtained from the preceding operation. Both partitions are of the set of letters present in the equation just after the block compression.

There are choices of the two partitions such that both of the following hold at the end of the phase:

- At least $\lfloor |S(U)|/6\rfloor$ letters of the original solution word are compressed.
- At least $(|U|+|V|-3n_v-4)/6$ letters of the original equation sides are compressed.

These counts are of letters taking part in compression, not the net decrease in the size of the stored equation. The first partition is chosen for the solution word; the second is chosen for the explicit words on the two sides of the equation.

## Depends on

- [One phase of recompression](phase.md)
- [Recompression algorithm for word equations](recompression.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Block compression after cutting variable boundaries](block-compression-after-cutting.md)
- [Pair compression for an alphabet partition](partition-pair-compression.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §3, Algorithm 7 and Claim 1 in the proof of Lemma 9 (both counts and the choice of partitions).
