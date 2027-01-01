# Minimum-weight multipartite clique on the restricted word RAM

Fix the number $k$ of labelled parts. Use the multipartite clique input with
$n\ge 1$ vertices per part and $\kappa\in\mathbb N$. All $k^2$ ordered weight
blocks $W$ are supplied, with every entry bounded in absolute value by
$n^\kappa$.

Accept and write $k$ vertex indices immediately after the input, one per part
in part order. They must form a selection $v$ satisfying
$S_W(v)\le S_W(u)$ for every selection $u$, where $S_W$ sums the weights for
part pairs $i<j$. Any minimizing selection is allowed; its weight alone is not
an answer. At $k=0$ the output is empty.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)
- [Weight blocks and selections for multipartite cliques](multipartite-clique-weights.md)

## Sources

- ATLAS, *Integer problems on the restricted word RAM*, paragraph 3, revision `98eed09c7e59`.
- Problem: Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), unrefereed preprint (2026), §5.3 (not read; unverified).
- Layout and output: anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`MinKClique`, `3sum-apsp/PaperStatements.lean`, lines 3561–3617](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3561-L3617) (not read; unverified).
