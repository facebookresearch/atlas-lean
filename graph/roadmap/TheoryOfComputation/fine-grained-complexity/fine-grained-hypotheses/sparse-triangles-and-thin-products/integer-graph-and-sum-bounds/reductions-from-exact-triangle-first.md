# The first group of integer 3SUM and shortest-path time bounds

**Proposed bounds to verify.** For each $\kappa\in\mathbb N$ the restricted word RAM solves 3SUM in $O(n^{1.99923})$ (Alman–Vassilevska Williams, preprint, Thm 22 (not read; unverified); Lean reference: `11b6c7e3` (not read; unverified)). Separately the min-plus product and directed APSP (with no negative closed walks) each have a $\widetilde O(n^{3-1/1944})$ bound and an $O(n^{2.99949})$ bound. Each bound quantifies its own uniform deterministic program, with the absolute input bound $n^\kappa$; in the tilde bounds the log exponent may depend on $\kappa$.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these results (cited at 11b6c7e3) (not read; unverified).

## Depends on

- [The restricted integer word RAM](../machine-and-inputs/restricted-integer-word-ram.md)
- [Distinct-position 3SUM](../machine-and-inputs/three-sum-positions.md)
- [Integer min-plus product](../machine-and-inputs/integer-min-plus-product.md)
- [Directed integer APSP](../machine-and-inputs/directed-apsp.md)

## Proof depends on

- [Tripartite exact triangle time](exact-triangle-tripartite-time.md)

## Proof outline

Formalize the reduction on the exact instance domain and show its running time in the restricted word RAM, including padding and all terminal outcomes.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Theorem 22 (Section 3.4) (not read; unverified).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `Items.Theorem_22_first`: [unfolded definitions and proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3888-L3910) (`3sum-apsp/PaperStatements.lean`, L3888–L3910) (not read; unverified); [ThreeSumApsp.wordRam_theorem_22_first](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/Challenge/PaperStatements.lean#L176-L178) (`3sum-apsp/Challenge/PaperStatements.lean`, L176–L178) (not read; unverified).
