# Uncrossing and compressing blocks in the basic procedure

The block step of Jeż's basic recompression algorithm guesses the lengths of the end blocks of variable images. It cuts these blocks off before compressing maximal blocks of explicit letters. The point of cutting first is that a block can straddle a variable boundary, even when neither side of the input equation contains that block explicitly.

## Expansion

This node covers the two parts of the correctness argument for `BlockComp`. The first concerns `CutPrefSuff`: for a nonerasing solution, popping the actual end blocks leaves a solution with the same solution word and no crossing block. The second concerns `BlockCompNCr`: when a letter has no crossing block, compressing its explicit maximal blocks implements its block compression on the solution word. Distinguish the soundness of arbitrary guesses from the choices that implement the compression for the given solution.

## Depends on

- [Block compression, crossing occurrences and cutting prefixes and suffixes](../recompression/recompression.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Recompression operations are sound](../recompression/recompression-operations-are-sound.md)

## Sources

- Artur Jeż, [Recompression: a simple and powerful technique for word equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016); [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §2, the block case of Lemma 4, `CutPrefSuff` in Lemma 7 and `BlockComp` in Lemma 8.
