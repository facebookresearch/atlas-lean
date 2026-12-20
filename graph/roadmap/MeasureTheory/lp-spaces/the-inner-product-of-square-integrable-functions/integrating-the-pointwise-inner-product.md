# Integrating the pointwise inner product

Let $\mu$ be a measure on a measurable space $X$, and let $E$ be an inner product space over the real or complex numbers. For $f,g\in L^2(\mu;E)$, the inner product is $\langle f,g\rangle_{L^2}=\int_X\langle f(x),g(x)\rangle_E\,d\mu(x)$, using representatives of the classes and the convention of linearity in the second argument. The inner product is zero for the zero measure, including on an empty space.

Source: Mathlib, [`MeasureTheory.L2.inner_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L2Space.lean#L136 "MeasureTheory.L2.inner_def").
