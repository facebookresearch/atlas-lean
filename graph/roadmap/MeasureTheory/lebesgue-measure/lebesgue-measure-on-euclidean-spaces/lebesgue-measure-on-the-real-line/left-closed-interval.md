# Lebesgue measure with the left endpoint included

For any real endpoints $a,b$, the set $[a,b)=\{x:a\le x<b\}$ has Lebesgue measure $\max(b-a,0)$. In particular the convention gives zero for the empty interval when $b\le a$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2A, Exercise 6, p. 23, for $a<b$; Mathlib includes the empty-interval cases.
- [Mathlib, `Real.volume_Ico`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L77).
