# Product measure by horizontal sections

Let $\mu$ on $X$ and $\nu$ on $Y$ be s-finite measures (countable sums of finite measures) on measurable spaces. Here $\mu\times\nu$ is the product measure on the product σ-algebra of $X\times Y$, defined by $(\mu\times\nu)(E)=\int_X\nu(\{y:(x,y)\in E\})\,d\mu(x)$ for $E$ in that σ-algebra. For $E$ measurable in the product σ-algebra, $(\mu\times\nu)(E)=\int_Y\mu(\{x:(x,y)\in E\})\,d\nu(y)$. Both integrals take values in $[0,\infty]$.

## Sources

- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
- [Mathlib, `MeasureTheory.Measure.prod_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L229-L232) gives the vertical-section formula for measurable sets.
- [Mathlib, `MeasureTheory.Measure.prod_apply_symm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L727-L730).
