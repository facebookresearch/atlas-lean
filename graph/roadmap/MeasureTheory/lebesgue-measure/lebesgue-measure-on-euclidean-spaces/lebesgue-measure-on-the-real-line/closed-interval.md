# Lebesgue measure of a closed interval

For real numbers $a,b$, the Lebesgue measure of $[a,b]=\{x:a\le x\le b\}$ is $\max(b-a,0)$. This includes a singleton when $a=b$ and the empty set when $b<a$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2A, result 2.14, p. 20, for $a<b$; Mathlib includes equal and reversed endpoints.
- [Mathlib, `Real.volume_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L87).
