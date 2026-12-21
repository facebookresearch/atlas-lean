# The unique block-length system coherent with a solution

Let $S$ solve the word equation $U=V$, with $S(X)$ nonempty for every variable occurring in $UV$. Call a block-length system **coherent with $S$** when both choices producing it agree with $S$:

- The first and last letters and the one-block flag for each variable describe $S(X)$ correctly.
- Two indexed visible blocks are in the same part exactly when the corresponding blocks under $S$ have the same letter and the same length.

There is exactly one such system, with its generating structure and partition and the equalities written in occurrence order. It has a solution: set $x_X$ to the length of the first block of $S(X)$ and, when $S(X)$ has more than one block, set $y_X$ to the length of its last block. Uniqueness concerns the coherent system, not the numerical solution of its equations.

## Depends on

- [The system of equations for visible block lengths](block-length-system.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Evaluating the lengths of visible blocks](evaluating-visible-block-lengths.md)

## Sources

- Artur Jeż, [*Recompression: a simple and powerful technique for word equations*](https://arxiv.org/abs/1203.3705v3), [author-listed manuscript of the Journal of the ACM paper](https://ii.uni.wroc.pl/~aje/#publications), arXiv:1203.3705v3 (2014), §2, p. 5 (nonerasing convention), §4, p. 16, Algorithm 9, definition of coherence and Lemma 16 with its proof.
