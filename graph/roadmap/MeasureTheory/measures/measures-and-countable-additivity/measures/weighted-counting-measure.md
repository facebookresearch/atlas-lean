# Counting measure with point weights

Let $(X,\mathcal S)$ be a measurable space and $w:X\to[0,\infty]$ a function. The measure with weights $w$ assigns to each $E\in\mathcal S$ the supremum of $\sum_{x\in F}w(x)$ over all finite $F\subseteq E$.

## Depends on

- [Measure](measure.md)

## Sources

- Mathlib: [sums of measures on measurable sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Sum.lean#L29-L41) and [Dirac mass on a measurable set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Dirac/Def.lean#L38-L40). For the finite-subsum expression, see [sums over a subtype](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean#L594-L597) and [the supremum of finite sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Order.lean#L319-L320).
- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
