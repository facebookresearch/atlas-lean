# Integer min-plus product in time $O(n^{2.99942})$

**Proposed bound to verify.** For every natural $\kappa$, the min-plus product of two square integer matrices can be solved deterministically on the restricted word RAM in $O(n^{2.99942})$ time for size $n$ and absolute input bound $n^\kappa$, with the specified input and output conventions (Alman–Vassilevska Williams, preprint, Thm 22 (not read; unverified); Lean reference: `11b6c7e3` (not read; unverified)). The program and slope may depend on $\kappa$ and must work for every admissible word width.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3) (not read; unverified).

## Depends on

- [The restricted integer word RAM](../machine-and-inputs/restricted-integer-word-ram.md)
- [Integer min-plus product](../machine-and-inputs/integer-min-plus-product.md)

## Proof depends on

- [Two additional time bounds for tripartite integer Exact Triangle](exact-triangle-three-time-bounds.md)

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Theorem 22 (Section 3.4) (not read; unverified).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Theorem_22_MinPlus`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L98-L107) (`3sum-apsp/EndStatement.lean`, L98–L107) (not read; unverified); [endStatement_theorem_22_MinPlus](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/EndStatement.lean#L66-L69) (`3sum-apsp/Challenge/EndStatement.lean`, L66–L69) (not read; unverified).
- anthropics/formal-math at the same commit: [the implemented reduction and its time loss](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean#L61-L85) (`3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean`, L61–L85) (not read; unverified).
