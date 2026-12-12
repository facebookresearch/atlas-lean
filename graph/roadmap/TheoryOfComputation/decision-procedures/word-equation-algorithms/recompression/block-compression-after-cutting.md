# Block compression after cutting variable boundaries

The procedure `BlockComp` is sound for every choice of guesses. Given a word equation $U=V$ with a solution $S$ nonempty on the occurring variables, let the cuts at each variable expose the initial and final runs of its image under $S$. A single-run image is popped only to the left.

For these guesses the output $U'=V'$ has a solution $S'$ such that $S'(U')$ is $S(U)$ with the block compression performed for every letter. Each maximal run $a^\ell$ of length $\ell>1$ is replaced by a fresh letter determined by $a$ and $\ell$. Cutting exposes the boundaries without changing the solution word; the subsequent noncrossing compressions act on disjoint runs of different letters.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Cutting prefixes and suffixes makes blocks noncrossing](cutting-uncrosses-blocks.md)
- [Compression of noncrossing blocks of one letter](noncrossing-block-compression.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §2, Algorithms 5–6 and Lemma 8 with its proof.
