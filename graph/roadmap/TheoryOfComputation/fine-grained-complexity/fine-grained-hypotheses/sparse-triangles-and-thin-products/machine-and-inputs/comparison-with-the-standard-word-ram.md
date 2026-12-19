# Comparing the restricted and standard word RAMs

Which time bounds can be transported between the restricted integer word RAM and the standard word RAM used by Alman and Vassilevska Williams? A comparison should specify the direction of simulation and the costs it preserves. It must account for the instruction sets, statically named versus word-held addresses, zero-initialized memory, the choice of width, and the cost of supplying input. The agreement of two time notations on one machine is a different question.

## Depends on

- [One step of the restricted integer word RAM](restricted-word-ram-step.md)
- [Initial memory for a list of input words](word-ram-input-memory.md)
- [Admissible word widths](admissible-word-width.md)
- [The word-RAM model](../../the-word-ram-model.md)

## Proof depends on

None.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), §1.2, Theorem 2, and §2, opening paragraph (standard word RAM; unrefereed preprint).
- anthropics/formal-math, [`machine comparison`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/docs/MACHINE.md#L47-L73).
- anthropics/formal-math, [`machine conventions`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3244-L3257).
