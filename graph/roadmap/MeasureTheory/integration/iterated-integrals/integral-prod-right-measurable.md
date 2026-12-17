# Measurability of a partial Bochner integral

Let $X$ and $Y$ be measurable spaces, let $\nu$ be an s-finite measure on $Y$, that is, a countable sum of finite measures (for instance a σ-finite measure), and let $E$ be a real normed vector space. If $f\colon X\times Y\to E$ is strongly measurable for the product σ-algebra, that is, a pointwise limit of a sequence of simple functions (measurable functions with finitely many values), then the function

$$x\mapsto\int_Y f(x,y)\,d\nu(y)$$

is strongly measurable on $X$. The integrals are Bochner integrals, which for real and complex functions are Lebesgue integrals: the integral of a section $y\mapsto f(x,y)$ that is not integrable is $0$, and every integral is $0$ when $E$ is not complete.

## Sources

- [Mathlib, `MeasureTheory.StronglyMeasurable.integral_prod_right'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L72-L75).
