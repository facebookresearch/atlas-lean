# Joint kernels from sequential transitions

Let $P:X\to Y$ and $Q:X\times Y\to Z$ be s-finite kernels. For a measurable set $E$ in $Y\times Z$ and input $x$, their composition-product gives $E$ mass $\int_Y Q((x,y),E_y)\,P(x,dy)$, where $E_y$ consists of the $z$ with $(y,z)\in E$. Here an s-finite kernel is a countable sum of finite kernels.

## Idea

The first output is retained, not discarded. It serves both as the first coordinate of the final pair and as information for choosing the second transition.

## Statements

- [The section formula for a joint transition](the-section-formula-for-a-joint-transition.md) (`ProbabilityTheory.Kernel.compProd_apply`)

## In Mathlib

- [`MeasureTheory.Measure.compProd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/MeasureCompProd.lean#L42 "MeasureTheory.Measure.compProd"): forming a joint measure from an initial measure and a transition kernel.
- [`ProbabilityTheory.Kernel.compProd_eq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/CompProdEqIff.lean#L58 "ProbabilityTheory.Kernel.compProd_eq_iff"): comparing joint measures by almost-everywhere equality of their conditional kernels.
