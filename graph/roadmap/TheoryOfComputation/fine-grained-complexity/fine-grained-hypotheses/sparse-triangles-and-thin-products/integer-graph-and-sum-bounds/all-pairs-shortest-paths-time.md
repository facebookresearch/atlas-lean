# Directed integer APSP in time $O(n^{2.99942})$

For every natural $\kappa$, directed all-pairs shortest paths with no negative closed walk can be solved deterministically on the restricted word RAM in $O(n^{2.99942})$ time for size $n$ and absolute input bound $n^\kappa$, with the specified input and output conventions (Alman–Vassilevska Williams, preprint, Thm 22; formalized at 11b6c7e3). The program and slope may depend on $\kappa$ and must work for every admissible word width.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3).

## Depends on

- [Rational time bound for a one-size word-RAM problem](../machine-and-inputs/rational-time-for-a-word-ram-problem.md)
- [Integer problem and layout definitions](../machine-and-inputs/integer-word-ram-problems.md)

## Proof depends on

- [Min-plus product time](min-plus-product-time.md)

## Proof outline

Formalize the reduction on the exact instance domain and show its running time in the restricted word RAM, including padding and all terminal outcomes.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Theorem 22 (Section 3.4).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Theorem_22_APSP`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L109-L126) (`3sum-apsp/EndStatement.lean`, L109–L126); [endStatement_theorem_22_APSP](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/EndStatement.lean#L71-L74) (`3sum-apsp/Challenge/EndStatement.lean`, L71–L74).
