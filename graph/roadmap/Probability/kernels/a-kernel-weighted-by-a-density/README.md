# A kernel weighted by a density

For an s-finite kernel $P:X\to Y$ and a jointly measurable weight $w:X\times Y\to[0,\infty]$, the reweighted kernel at an input $x$ assigns any set $A\subseteq Y$ mass $\int_A w(x,y)\,P(x,dy)$. Here an s-finite kernel is a countable sum of finite kernels.

## Idea

A weight need not integrate to one. Doubling it everywhere doubles the output measure rather than producing a normalized transition.

## Statements

- [Mass under reweighting of an s-finite kernel](mass-under-reweighting-of-an-s-finite-kernel.md) (`ProbabilityTheory.Kernel.withDensity_apply'`)

## In Mathlib

- [`MeasureTheory.Measure.compProd_withDensity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/WithDensity.lean#L46 "MeasureTheory.Measure.compProd_withDensity"): moving the conditional weight onto the joint measure.
