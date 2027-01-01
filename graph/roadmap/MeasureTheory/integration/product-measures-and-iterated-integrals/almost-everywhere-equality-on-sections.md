# Almost everywhere equality on a product passes to almost every section

Let $X$ and $Y$ be measurable spaces with measures $\mu$ and $\nu$, respectively. Suppose $\nu$ is s-finite, meaning that it is a countable sum of finite measures. Let $Z$ be any set and $f,g:X\times Y\to Z$ any two functions.

If $f=g$ almost everywhere for the product measure $\mu\otimes\nu$, then for $\mu$-almost every $x\in X$ the maps $y\mapsto f(x,y)$ and $y\mapsto g(x,y)$ agree $\nu$-almost everywhere. The exceptional set in $Y$ may depend on $x$.

No finiteness condition on $\mu$, measurable structure on $Z$ or measurability of either function is assumed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MeasureTheory.Measure.ae_ae_eq_curry_of_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L444-L446 "MeasureTheory.Measure.ae_ae_eq_curry_of_prod"), with the [s-finiteness assumption on the second measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L227).
