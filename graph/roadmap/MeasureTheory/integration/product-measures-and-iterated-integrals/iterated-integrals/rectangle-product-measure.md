# Outer measure of a Cartesian rectangle

Let $\mu$ be a measure on a measurable space $X$, and let $\nu$ be an s-finite measure on a measurable space $Y$ (a countable sum of finite measures). Here $\mu\times\nu$ is the product measure on the product σ-algebra of $X\times Y$, defined by $(\mu\times\nu)(E)=\int_X\nu(\{y:(x,y)\in E\})\,d\mu(x)$ for $E$ in that σ-algebra. For arbitrary subsets $A\subseteq X$ and $B\subseteq Y$, $(\mu\times\nu)(A\times B)=\mu(A)\nu(B)$. Measures here are evaluated as outer measures on arbitrary sets; the extended product takes $0\cdot\infty=\infty\cdot0=0$.

## Sources

- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
- [Mathlib, `MeasureTheory.Measure.prod_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L229-L232) gives the vertical-section formula for measurable sets.
- [Mathlib, `MeasureTheory.Measure.prod_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L234-L238).
