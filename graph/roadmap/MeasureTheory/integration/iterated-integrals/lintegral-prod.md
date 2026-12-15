# Tonelli's theorem as a product integral

Let $X$ and $Y$ be measurable spaces, let $\mu$ be a measure on $X$ and $\nu$ an s-finite measure on $Y$, that is, a countable sum of finite measures (for instance a σ-finite measure), and let $\mu\times\nu$ be the product measure as Mathlib builds it: the measure on $X\times Y$ obtained by integrating against $\mu$ the images of $\nu$ under the maps $y\mapsto(x,y)$. If $f\colon X\times Y\to[0,\infty]$ is almost everywhere measurable for $\mu\times\nu$, that is, equal $\mu\times\nu$-almost everywhere to a function measurable for the product σ-algebra, then

$$\int_{X\times Y} f\,d(\mu\times\nu)=\int_X\Big(\int_Y f(x,y)\,d\nu(y)\Big)\,d\mu(x)$$

in $[0,\infty]$. Here the integral of a function $h$ with values in $[0,\infty]$ against a measure $\rho$, measurable or not, is the supremum of $\sum_j c_j\rho(A_j)$ over the simple functions $\sum_j c_j\chi_{A_j}\le h$ with $A_j$ disjoint measurable sets and $c_j\in[0,\infty]$, so the inner integrals are defined at every point and both sides may be infinite.

## Sources

- [Mathlib, `MeasureTheory.lintegral_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L1037-L1040).
- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
