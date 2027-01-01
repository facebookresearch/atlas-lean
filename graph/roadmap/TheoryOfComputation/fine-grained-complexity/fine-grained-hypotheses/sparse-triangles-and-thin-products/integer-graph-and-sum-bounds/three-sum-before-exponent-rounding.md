# Integer 3SUM before rounding the exponents

**Proposed bounds to verify.** For each natural $\kappa$ the two bounds $n^{2-1/1296+o(1)}$ and $n^{2-0.00175/2+o(1)}$ both hold on the restricted word RAM for deterministic 3SUM on lists of $n$ integers bounded by $n^\kappa$ (Alman–Vassilevska Williams, preprint, Thm 22 (not read; unverified); Lean reference: `11b6c7e3` (not read; unverified)). In each bound use a possibly different program, slope, constant $C$ and real sequence $e_n\to0$, with time bounded by $C\cdot(n^{a+e_n}+1)$ for the displayed base exponent $a$.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3) (not read; unverified).

## Depends on

- [The restricted integer word RAM](../machine-and-inputs/restricted-integer-word-ram.md)
- [Distinct-position 3SUM](../machine-and-inputs/three-sum-positions.md)

## Proof depends on

- [Two additional time bounds for tripartite integer Exact Triangle](exact-triangle-three-time-bounds.md)

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Theorem 22 (Section 3.4) (not read; unverified).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Items.Theorem_22_threeSum`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3912-L3920) (`3sum-apsp/PaperStatements.lean`, L3912–L3920) (not read; unverified); [ThreeSumApsp.wordRam_theorem_22_threeSum](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/PaperStatements.lean#L184-L187) (`3sum-apsp/Challenge/PaperStatements.lean`, L184–L187) (not read; unverified).
- anthropics/formal-math at the same commit: [the implemented reduction and its time loss](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean#L130-L148) (`3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean`, L130–L148) (not read; unverified).
