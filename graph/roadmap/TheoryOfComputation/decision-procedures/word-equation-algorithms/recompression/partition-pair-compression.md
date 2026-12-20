# Pair compression for an alphabet partition

Let $L,R$ partition the letter alphabet of a word equation $U=V$. The procedure `PairComp` is sound for every choice of guesses. For every solution $S$, nonempty on the occurring variables, some choices return an equation $U'=V'$ with a solution $S'$ whose word $S'(U')$ is obtained from $S(U)$ by compressing all pairs $ab$ with $a\in L$ and $b\in R$. Each such pair is replaced throughout by its own fresh letter.

The procedure first pops letters to make the selected pairs noncrossing and then compresses them. Occurrences of selected pairs cannot overlap: their first letters are in $L$ and their second letters are in $R$.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Popping makes the selected pairs noncrossing](popping-uncrosses-pairs.md)
- [Compression of a noncrossing pair](noncrossing-pair-compression.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §2, Algorithm 4 and Lemma 6 with its proof.
