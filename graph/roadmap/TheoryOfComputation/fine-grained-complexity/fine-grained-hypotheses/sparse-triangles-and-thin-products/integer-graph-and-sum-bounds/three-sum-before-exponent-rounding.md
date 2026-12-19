# Integer 3SUM before rounding the exponents

For each natural $\kappa$ the two bounds $n^{2-1/1296+o(1)}$ and $n^{2-0.00175/2+o(1)}$ both hold on the restricted word RAM for deterministic 3SUM on lists of $n$ integers bounded by $n^\kappa$ (Alman–Vassilevska Williams, preprint, Thm 22; formalized at 11b6c7e3). In each bound use a possibly different program, slope, constant $C$ and real sequence $e_n\to0$, with time bounded by $C\cdot(n^{a+e_n}+1)$ for the displayed base exponent $a$.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3).

## Depends on

- [A vanishing exponent in one-size word-RAM time](../machine-and-inputs/vanishing-exponent-in-word-ram-time.md)
- [Integer problem and layout definitions](../machine-and-inputs/integer-word-ram-problems.md)

## Proof depends on

- [Two additional time bounds for tripartite integer Exact Triangle](exact-triangle-three-time-bounds.md)

## Proof outline

Reduce through Convolution-3SUM. The two Triangle bounds with savings $1/648$ and $0.00175$ give 3SUM savings $1/1296$ and $0.00175/2$, respectively, up to fixed polylogarithmic factors. Convert those factors to an exponent loss tending to zero while keeping the original distinct-position and input-size conventions.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Theorem 22 (Section 3.4).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Items.Theorem_22_threeSum`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3912-L3920) (`3sum-apsp/PaperStatements.lean`, L3912–L3920); [ThreeSumApsp.wordRam_theorem_22_threeSum](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/PaperStatements.lean#L184-L187) (`3sum-apsp/Challenge/PaperStatements.lean`, L184–L187).
- anthropics/formal-math at the same commit: [the implemented reduction and its time loss](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean#L130-L148) (`3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean`, L130–L148).
