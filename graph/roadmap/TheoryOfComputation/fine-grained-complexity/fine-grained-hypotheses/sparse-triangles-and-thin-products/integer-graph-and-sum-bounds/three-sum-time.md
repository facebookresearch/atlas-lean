# Integer 3SUM in time $O(n^{1.9992})$

**Proposed bound to verify.** For every natural $\kappa$, 3SUM on a list of $n$ integers with distinct positions can be solved deterministically on the restricted word RAM in $O(n^{1.9992})$ time for size $n$ and absolute input bound $n^\kappa$, with the specified input and output conventions (Alman–Vassilevska Williams, preprint, Thm 22 (not read; unverified); Lean reference: `11b6c7e3` (not read; unverified)). The program and slope may depend on $\kappa$ and must work for every admissible word width.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3) (not read; unverified).

## Depends on

- [The restricted integer word RAM](../machine-and-inputs/restricted-integer-word-ram.md)
- [Distinct-position 3SUM](../machine-and-inputs/three-sum-positions.md)

## Proof depends on

- [Tripartite exact triangle time](exact-triangle-tripartite-time.md)

## Proof outline

Formalize the reduction on the exact instance domain and show its running time in the restricted word RAM, including padding and all terminal outcomes.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Theorem 22 (Section 3.4) (not read; unverified).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Theorem_22_3SUM`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L88-L96) (`3sum-apsp/EndStatement.lean`, L88–L96) (not read; unverified); [endStatement_theorem_22_3SUM](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/EndStatement.lean#L61-L64) (`3sum-apsp/Challenge/EndStatement.lean`, L61–L64) (not read; unverified).
