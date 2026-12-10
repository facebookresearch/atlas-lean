# Removing a subset of finite measure

For a measure $\mu$ on $X$, let $D\subseteq E\subseteq X$. Suppose that $D$ is measurable for the completion of $\mu$ and $\mu(D)<\infty$. Then $\mu(E\setminus D)=\mu(E)-\mu(D)$. No measurability of $E$ is required: on arbitrary sets the values are outer measures. When $\mu(E)=\infty$, subtracting the finite term leaves $\infty$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2C, result 2.57(b), p. 42, for measurable $D$ and $E$; the completion-measurable and arbitrary-set hypotheses are those in Mathlib.
- [Mathlib, `MeasureTheory.measure_sdiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Basic.lean#L214-L218).
