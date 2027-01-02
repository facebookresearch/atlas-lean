# Tripartite integer Exact Triangle in time $O(n^{2.9983})$

**Proposed bound to verify.** For every natural $\kappa$, tripartite Exact Triangle on three parts of size $n$ can be solved deterministically on the restricted word RAM in $O(n^{3-0.0017})$ time for size $n$ and absolute input bound $n^\kappa$, with the specified input and output conventions. The program and slope may depend on $\kappa$ and must work for every admissible word width.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3) (not read; unverified).

## Depends on

- [The restricted integer word RAM](../machine-and-inputs/restricted-integer-word-ram.md)
- [Tripartite Exact Triangle](../machine-and-inputs/tripartite-exact-triangle.md)

## Proof depends on

- [Two additional time bounds for tripartite integer Exact Triangle](exact-triangle-three-time-bounds.md)

## Proof outline

Formalize the reduction on the exact instance domain and show its running time in the restricted word RAM, including padding and all terminal outcomes.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Theorem 19 (Section 3.3) (not read; unverified).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Theorem_19`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L72-L86) (`3sum-apsp/EndStatement.lean`, L72–L86) (not read; unverified); [endStatement_theorem_19](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/EndStatement.lean#L56-L59) (`3sum-apsp/Challenge/EndStatement.lean`, L56–L59) (not read; unverified).
