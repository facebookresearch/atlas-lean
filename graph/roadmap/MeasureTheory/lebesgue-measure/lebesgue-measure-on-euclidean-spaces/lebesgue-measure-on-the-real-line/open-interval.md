# Lebesgue measure of an open interval

For $a,b\in\mathbb R$, the Lebesgue measure of $\{x:a<x<b\}$ equals $\max(b-a,0)$. Thus the formula also covers $b\le a$, when the interval is empty.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2A, Exercise 6, p. 23, for $a<b$; Mathlib includes the empty-interval cases.
- [Mathlib, `Real.volume_Ioo`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L97).
