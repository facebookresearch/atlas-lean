# Integer Exact Triangle on simple undirected graphs

**Proposed bound to verify.** For every natural $\kappa$, one deterministic program on the restricted word RAM decides whether three pairwise adjacent vertices of an $n$-vertex simple undirected graph have total weight zero, with weights given by a symmetric integer matrix, in $O(n^{2.9983})$ time. The input bound $n^\kappa$ applies to the adjacency bits and the weights supplied (zero for absent edges).

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3) (not read; unverified).

## Depends on

- [The restricted integer word RAM](../machine-and-inputs/restricted-integer-word-ram.md)
- [Undirected Exact Triangle](../machine-and-inputs/graph-exact-triangle.md)

## Proof depends on

- [Tripartite exact triangle time](exact-triangle-tripartite-time.md)

## Proof outline

Formalize the reduction on the exact instance domain and show its running time in the restricted word RAM, including padding and all terminal outcomes.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Theorem 2 (Section 1.2), its Exact Triangle bound (not read; unverified).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Items.Theorem_2_graphs`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L4160-L4163) (`3sum-apsp/PaperStatements.lean`, L4160–L4163) (not read; unverified); [ThreeSumApsp.wordRam_theorem_2_graphs](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/PaperStatements.lean#L252-L254) (`3sum-apsp/Challenge/PaperStatements.lean`, L252–L254) (not read; unverified).
