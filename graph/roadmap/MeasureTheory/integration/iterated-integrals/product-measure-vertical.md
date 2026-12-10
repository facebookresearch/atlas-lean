# Product measure by vertical sections

On measurable spaces $X,Y$ take a measure $\mu$ on $X$ and an s-finite measure $\nu$ on $Y$, meaning that $\nu$ is a countable sum of finite measures. For each product-measurable $E\subseteq X\times Y$, its product measure is $\int_X\nu(\{y:(x,y)\in E\})\,d\mu(x)$, with the nonnegative integral allowed to be infinite.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §5A, Definition 5.25 and the preceding section formula, p. 126, for σ-finite factors; Mathlib requires only s-finiteness of the second measure.
- [Mathlib, `MeasureTheory.Measure.prod_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L227-L232).
