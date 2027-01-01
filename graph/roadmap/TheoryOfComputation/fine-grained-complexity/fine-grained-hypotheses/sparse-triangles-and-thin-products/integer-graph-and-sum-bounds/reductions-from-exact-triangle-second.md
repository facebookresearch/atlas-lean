# Polylogarithmic bounds for integer min-plus product and directed APSP

**Proposed bounds to verify.** On the restricted word RAM, for each $\kappa\in\mathbb N$, the min-plus product and directed APSP (with no negative closed walks) each have a $\widetilde O(n^{3-0.00175/3})$ bound (Alman–Vassilevska Williams, preprint, Thm 22 (not read; unverified); Lean reference: `11b6c7e3` (not read; unverified)). Each bound quantifies its own uniform deterministic program, with the absolute input bound $n^\kappa$; the log exponent may depend on $\kappa$. The other clauses of the same source endpoint are the [rounded 3SUM bound](three-sum-time.md), the [rounded min-plus product bound](min-plus-product-time.md), and the [rounded directed APSP bound](all-pairs-shortest-paths-time.md).

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3) (not read; unverified).

## Depends on

- [The restricted integer word RAM](../machine-and-inputs/restricted-integer-word-ram.md)
- [Integer min-plus product](../machine-and-inputs/integer-min-plus-product.md)
- [Directed integer APSP](../machine-and-inputs/directed-apsp.md)

## Proof depends on

- [Two additional time bounds for tripartite integer Exact Triangle](exact-triangle-three-time-bounds.md)

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Theorem 22 (Section 3.4) (not read; unverified).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement: the second and third conjuncts of `Items.Theorem_22_second`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3888-L3910) (`3sum-apsp/PaperStatements.lean`, L3888–L3910) (not read; unverified); [ThreeSumApsp.wordRam_theorem_22_second](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/PaperStatements.lean#L180-L182) (`3sum-apsp/Challenge/PaperStatements.lean`, L180–L182) (not read; unverified).
- anthropics/formal-math at the same commit: [the implemented reduction and its time loss](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean#L80-L113) (`3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean`, L80–L113) (not read; unverified).
