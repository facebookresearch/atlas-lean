# Space used by basic recompression

Let $n=|U|+|V|$ be the input length of a satisfiable word equation, with nonempty images for the occurring variables. In the basic `WordEqSat` procedure the lengths of runs popped by `BlockComp` are stored explicitly as numbers. For suitable nondeterministic choices the successful computation stores equations of length $O(n)$ and uses $O(n^2)$ additional bits of space.

Here equation length counts symbols, not bits. The one-phase equation-length estimate bounds the number of stored symbols; the exponent-of-periodicity bound for a length-minimal solution bounds the bit cost of the popped block lengths. Both space estimates must hold throughout the **same run** on which the tracked solution progresses to acceptance.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [One phase of recompression](phase.md)
- [Length-minimal solution of a word equation](../minimal-solutions/length-minimal-solution.md)

## Proof depends on

- [Proof obligation: progress along an accepting recompression run](solution-progress-in-basic-recompression.md)
- [Change in equation length during one phase](change-in-equation-length-per-phase.md)
- [Exponential bound on the exponent of periodicity](../minimal-solutions/exponential-bound-on-exponent-of-periodicity.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §3, Lemma 9, first assertion and its proof (symbol count and encoding of popped blocks); §2, Lemma 1.
