# A set function induces an outer measure by covers

Let $X$ be a set. Suppose $m$ assigns a value in $[0,∞]$ to every subset of $X$, with $m(∅)=0$. Its induced outer measure assigns to $S$ the infimum of $∑_n m(E_n)$ over all sequences of subsets whose union contains $S$.

Source: Mathlib, [`MeasureTheory.OuterMeasure.ofFunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/OfFunction.lean#L56 "MeasureTheory.OuterMeasure.ofFunction").
