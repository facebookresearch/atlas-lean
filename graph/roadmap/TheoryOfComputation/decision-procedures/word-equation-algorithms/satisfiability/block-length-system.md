# The system of equations for visible block lengths

For a word equation $U=V$, a **prefix-suffix structure** specifies, for each occurring variable $X$, the first and last letters $a_X,b_X$ of its intended nonempty value and whether the value consists of one block. A block is a maximal nonempty run of a single letter. In the one-block case $a_X=b_X$.

Use a positive integer parameter $x_X$ for the length of the first block and, unless there is only one block, a second parameter $y_X$ for the length of the last. The **parametrized visible blocks** are read from left to right on $U$, then separately on $V$:

- Each explicit letter contributes itself with length one. A one-block variable contributes its letter with length $x_X$.
- Any other variable contributes $a_X$ with length $x_X$ on its left boundary and $b_X$ with length $y_X$ on its right boundary. These are distinct runs; the interior of the variable is not scanned.
- Join adjacent contributions of the same letter across symbol boundaries, adding their lengths. Never join across the equality sign.

Write the resulting list as $(a_i,e_i)$, with $a_i$ a letter and $e_i$ a linear expression. Jeż's `WordtoDioph` chooses a partition of the indices in which each part has a single letter. It returns the partition, the expressions and the following **block-length system** $D$:

1. Require each introduced parameter to be at least one.
2. Within each part, in occurrence order $i_1,\ldots,i_t$, include the equations $e_{i_j}=e_{i_{j+1}}$ for $1\le j<t$.

A singleton part adds no equality. There are no disequalities between parts. If both sides are empty the list, partition and system are empty.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)

## Proof depends on

None.

## Sources

- Artur Jeż, [*Recompression: a simple and powerful technique for word equations*](https://arxiv.org/abs/1203.3705v3), [author-listed manuscript of the Journal of the ACM paper](https://ii.uni.wroc.pl/~aje/#publications), arXiv:1203.3705v3 (2014), §2, pp. 5–6 (blocks and visibility), §4, pp. 14–16 (prefix-suffix structures, proof of Lemma 13, equation (2) and Algorithm 9).
