# Zero-weight multipartite clique with a triangle saving

**Proposed bound to verify.** For every natural $\kappa$, for each fixed $k\ge3$, zero-weight $k$-clique on $k$ parts of size $n$ can be solved deterministically on the restricted word RAM in $O(n^{k-0.0017\lfloor k/3\rfloor})$ time for size $n$ and absolute input bound $n^\kappa$, with the specified input and output conventions. The program and slope may depend on $\kappa$ and must work for every admissible word width.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3) (not read; unverified).

## Depends on

- [The restricted integer word RAM](../machine-and-inputs/restricted-integer-word-ram.md)
- [Zero-weight multipartite clique](../machine-and-inputs/zero-weight-clique.md)

## Proof depends on

- [Tripartite exact triangle time](exact-triangle-tripartite-time.md)

## Proof outline

Formalize the reduction on the exact instance domain and show its running time in the restricted word RAM, including padding and all terminal outcomes.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Corollary 39 (Section 5.3) (not read; unverified).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Corollary_39_ZeroWeight`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L128-L137) (`3sum-apsp/EndStatement.lean`, L128–L137) (not read; unverified); [endStatement_corollary_39_zeroWeight](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/EndStatement.lean#L76-L80) (`3sum-apsp/Challenge/EndStatement.lean`, L76–L80) (not read; unverified).
- The real-valued time-bound formulation of the same result, anthropics/formal-math at the same commit: [Corollary 39 and agreement of time models](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3771-L3776) (`3sum-apsp/PaperStatements.lean`, L3771–L3776) (not read; unverified), [zero-weight clause](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L4060-L4067) (`3sum-apsp/PaperStatements.lean`, L4060–L4067) (not read; unverified).
