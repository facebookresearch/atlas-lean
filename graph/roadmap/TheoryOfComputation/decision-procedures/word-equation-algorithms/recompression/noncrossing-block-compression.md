# Compression of noncrossing blocks of one letter

For a letter $a$ of a word equation $U=V$, the procedure `BlockCompNCr` is sound: it cannot turn an unsatisfiable equation into a satisfiable one.

Let $S$ be a solution, nonempty on the occurring variables. Suppose no maximal block of $a$ crosses a variable boundary on either evaluated side: each block is explicit in that side or is contained in one variable image. Then the output $U'=V'$ has a solution $S'$ whose word $S'(U')$ is the block compression of $S(U)$ for $a$. For each length $\ell>1$, all maximal runs $a^\ell$ are replaced by the same fresh letter $a_\ell$, different for different lengths. A run is maximal if it extends by $a$ in neither direction.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Recompression operations are sound](recompression-operations-are-sound.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §2, “Operations,” Definition 1, Algorithm 2 and the block case of Lemma 4.
