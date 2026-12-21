# Evaluating the lengths of visible blocks

Let $S$ be a substitution for a word equation $U=V$, nonempty on every occurring variable. Suppose its prefix-suffix structure records the actual first and last letters of each $S(X)$ and correctly identifies the one-block values. Assign $x_X$ the length of the first block of $S(X)$ and, for a value with more than one block, $y_X$ the length of the last.

On each evaluated side, call a maximal block **visible** if it comes from explicit letters, crosses a symbol boundary, or occurs at the beginning or end of a substituted variable value. Count occurrences on the two sides separately and in order, ignoring blocks wholly internal to a variable value that touch neither end.

If the parametrized visible blocks are $(a_i,e_i)$ for $1\le i\le k$, there are exactly $k$ visible block occurrences after substitution. For each $i$, the corresponding occurrence consists of the letter $a_i$ repeated as many times as the value of $e_i$ under the assignment above.

## Depends on

- [The system of equations for visible block lengths](block-length-system.md)
- [Substitution of words for variables in a word](../../string-constraints-and-word-equations/ordinary-word-equations/eval-word.md)

## Proof depends on

None.

## Sources

- Artur Jeż, [*Recompression: a simple and powerful technique for word equations*](https://arxiv.org/abs/1203.3705v3), [author-listed manuscript of the Journal of the ACM paper](https://ii.uni.wroc.pl/~aje/#publications), arXiv:1203.3705v3 (2014), §2, p. 6, Definition 1 and the visibility convention; §4, p. 15, Lemma 14 and its proof.
