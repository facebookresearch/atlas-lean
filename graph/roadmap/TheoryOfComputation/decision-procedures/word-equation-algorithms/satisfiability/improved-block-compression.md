# Improved block compression uses space proportional to the current equation

Jeż's `BlockCompImp` guesses a prefix–suffix structure and a partition of its parametrized visible maximal blocks. It verifies that the resulting block-length system has a natural solution, pops the end blocks symbolically, and replaces the blocks of each part by its own fresh letter. It does not store the lengths of the popped blocks as integers.

The procedure is sound: if the resulting equation is satisfiable, so was the input. For a solution $\sigma$ with nonempty images of the occurring variables, choices made according to $\sigma$, using its coherent system, yield the same equation, up to renaming letters, as basic block compression implementing the compression for $\sigma$. In particular, improved block compression is complete. Its workspace is at most a constant times the bit size of the current equation $U=V$.

## Depends on

- [The block-length system and coherence with a solution](constructing-block-length-systems.md)
- [Basic block compression for word equations](../recompression/recompression.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Soundness of the recompression operations](../recompression/recompression-operations-are-sound.md)
- [Uncrossing and compressing blocks in the basic procedure](basic-block-compression-correctness.md)
- [The system equating block lengths is small](constructed-block-length-systems-are-small.md)
- [Testing a small linear Diophantine system in linear space](testing-small-block-length-systems.md)
- [A solution determines its coherent block-length system](coherent-block-length-system.md)
- [Symbolic popping exposes the visible maximal blocks](exposing-parametrized-blocks.md)

## Sources

- Artur Jeż, [Recompression: a simple and powerful technique for word equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016); [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §4, Algorithm 11 and Lemma 18.
