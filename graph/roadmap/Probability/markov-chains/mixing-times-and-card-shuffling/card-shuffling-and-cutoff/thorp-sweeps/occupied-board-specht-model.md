# Tabloid Specht modules and all-copy subgroups on occupied boards

Let $\lambda$ be a Young diagram, with its cells as labels and rows numbered from zero. A tabloid of $\lambda$ is a row assignment of the cells of the form $x \mapsto \operatorname{row}(p(x))$ for a permutation $p$ of the cells, so labellings that differ by permuting labels within rows give the same tabloid. The tabloid space is the complex Hilbert space with one orthonormal basis vector $e_t$ for each tabloid $t$, and a permutation $p$ of the cells acts on it by the unitary operator that relabels tabloids, sending $e_t$ to $e_{t \circ p^{-1}}$. The polytabloid is

$$
\sum_{q} \operatorname{sign}(q)\, e_{t_0 \circ q^{-1}},
$$

the sum over the permutations $q$ of the cells that keep every cell in its column, where $t_0$ is the base tabloid, which places each cell in the row it lies in. The Specht space $V_\lambda$ is the complex linear span of the images of the polytabloid under all permutations of the cells, with the inner product inherited from the tabloid space, and the Specht representation is the action of the permutations of the cells on $V_\lambda$.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- The action on the Specht space preserves its inherited inner product ([Specht action is unitary](../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/specht-representation-inner.md)).
- A bijection from a set of labels to the cells transfers the Specht representation to that set ([relabelling](../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/relabel.md)). On a set of occupied squares of a rectangular board, the row group consists of the permutations of the occupied squares that preserve each occupied row ([row group](../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/row-group.md)), and the column group of those that preserve each occupied column ([column group](../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/column-group.md)).
- A complete family of copies consists of isometric equivariant embeddings with pairwise orthogonal images whose sum contains the image of every intertwiner from the source representation; when the source is irreducible these are all its multiplicity copies ([complete copies](../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/complete-copies.md)). The overlap operator of two embeddings includes through the second and takes the adjoint of the first ([overlap operator](../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/overlap-operator.md)), and the all-copy overlap of two families sums the squared operator norms of the overlap operators over all pairs ([all-copy overlap](../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/all-copy-overlap.md)).

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OccupiedOverlap.lean#L9-L231)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/WeightedSweepMoments.lean#L9-L157)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CoordinateTrace.lean#L67-L329)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
