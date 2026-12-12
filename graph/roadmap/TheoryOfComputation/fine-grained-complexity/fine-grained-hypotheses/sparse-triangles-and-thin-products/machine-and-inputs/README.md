# Machine and inputs

Alman and Vassilevska Williams count operations on logarithmic-width words. The restricted instruction set, input layout and uniformity in the width below are specified by the companion formalization.

## Machine

- [One step of the restricted integer word RAM](restricted-word-ram-step.md)
- [Bounded execution of a restricted word-RAM program](bounded-word-ram-execution.md)
- [A larger step budget preserves a halted run](halting-is-stable-under-a-larger-budget.md)
- [Initial memory for a list of input words](word-ram-input-memory.md)
- [Admissible word widths](admissible-word-width.md)

## Problems and time bounds

- [Correctness of one run on a size-indexed problem](correct-one-size-word-ram-run.md)
- [Solving a word-RAM problem on a parameterized domain](word-ram-time-on-a-parameterized-domain.md)
- [Integer-power bound for a natural step budget](integer-power-step-bound.md)
- [Rational time bound for a one-size word-RAM problem](rational-time-for-a-word-ram-problem.md)
- [Power and logarithm time bounds for a one-size word-RAM problem](power-log-time-for-a-word-ram-problem.md)
- [A polylogarithmic factor in one-size word-RAM time](polylogarithmic-time-factor.md)
- [A vanishing exponent in one-size word-RAM time](vanishing-exponent-in-word-ram-time.md)

## Comparisons

- [Extending an integer-power bound to sizes zero and one](power-bound-including-sizes-zero-and-one.md)
- [Rounding a real budget to a natural step bound](rounding-a-real-step-budget.md)
- [Agreement of rational and real word-RAM time bounds](agreement-of-rational-and-real-word-ram-time.md)
- [Comparing the restricted and standard word RAMs](comparison-with-the-standard-word-ram.md)

## Problem layouts

- [Integer problems on the restricted word RAM](integer-word-ram-problems.md)
- [Thin products, lopsided triangles, and persistent queries](thin-matrix-query-model.md)
- [Decay and entropy parameters for thin products](thin-product-decay-parameters.md)
- [Phased hinted Boolean matrix products](three-hinted-boolean-products.md)

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), §1.2, Theorem 2, and §2, opening paragraph (standard word RAM; unrefereed preprint).
- anthropics/formal-math, [`Machine and word-width conventions`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/docs/MACHINE.md#L32-L94).
