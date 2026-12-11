# The block-length system of a word equation

For a word equation $U=V$, a **prefix–suffix structure** specifies the first and last letters $a_X,b_X$ of the proposed nonempty image of each occurring variable $X$, and whether that image is a single block of one letter. Write $x_X$ for the length of its initial block and $y_X$ for the length of its final block; a single-block image uses only $x_X$.

A maximal block is a run of one letter that cannot be extended on either side by that letter. A block is visible if an occurrence is explicit in the equation, crosses a variable boundary in the substituted word, or is a prefix or suffix of a variable image. With only the prefix–suffix structure specified, the corresponding visible blocks are parametrized: their lengths are expressions $e_i$ formed from explicit letters and the lengths of variable prefixes and suffixes.

Jeż's `WordtoDioph` indexes the parametrized visible maximal block occurrences from left to right, then guesses a partition of those occurrences. Each part contains blocks of just one letter. Write the indices in each part in their inherited occurrence order, $i_1<\cdots<i_t$. For this part the system contains the chain

$$
e_{i_1}=e_{i_2},\quad e_{i_2}=e_{i_3},\quad \ldots,\quad e_{i_{t-1}}=e_{i_t}.
$$

A singleton part contributes no equality. The system $D$ also requires every introduced parameter to be at least one. The procedure returns the partition, the expressions and $D$; it does not add disequalities between distinct parts.

A system is **coherent with a solution** $\sigma$ when the prefix–suffix data agree with the images $\sigma(X)$ and two blocks belong to the same part exactly when their actual visible maximal blocks are equal as words.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Block compression and crossing occurrences](../recompression/recompression.md)

## Proof depends on

None.

## Sources

- Artur Jeż, [Recompression: a simple and powerful technique for word equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016); [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §2, “Visible lengths of blocks”; §4, “Constructing a small Diophantine system from a word equation,” Algorithm 9 and the definition of coherence preceding Lemma 16.
