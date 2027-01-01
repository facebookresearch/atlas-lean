# Zero-weight multipartite clique on the restricted word RAM

Fix the number $k$ of labelled parts and let $n,\kappa\in\mathbb N$. Use the
multipartite clique input: $n$ vertices per part, with all $k^2$ ordered
weight blocks $W$ supplied and every entry bounded in absolute value by
$n^\kappa$.

Accept exactly when there is a choice $v$ of one vertex per part whose total
weight $S_W(v)$ over the part pairs $i<j$ is zero. This is a decision problem:
no indices are requested. If $n=0$ and $k>0$, reject. With no parts the empty
selection has weight zero.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)
- [Weight blocks and selections for multipartite cliques](multipartite-clique-weights.md)

## Sources

- ATLAS, *Integer problems on the restricted word RAM*, paragraph 3, revision `98eed09c7e59`.
- Problem: Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), unrefereed preprint (2026), §5.3 (not read; unverified).
- Layout and decision rule: anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`ZeroWeightKClique`, `3sum-apsp/EndStatement.lean`, lines 69–137](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L69-L137) (not read; unverified).
