# Outer measure of a Cartesian rectangle

Let $\mu$ be a measure on a measurable space $X$, and let $\nu$ be an s-finite measure on a measurable space $Y$ (a countable sum of finite measures). For arbitrary subsets $A\subseteq X$ and $B\subseteq Y$, $(\mu\times\nu)(A\times B)=\mu(A)\nu(B)$. Measures here are evaluated as outer measures on arbitrary sets; the extended product takes $0\cdot\infty=\infty\cdot0=0$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §5A, Example 5.26, p. 127, for measurable factors and σ-finite measures; Mathlib states the unrestricted-set formula.
- [Mathlib, `MeasureTheory.Measure.prod_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L234-L238).
