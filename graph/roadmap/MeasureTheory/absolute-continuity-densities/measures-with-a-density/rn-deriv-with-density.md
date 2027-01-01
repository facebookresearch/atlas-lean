# Radon–Nikodym derivative of a measure with a density

Let $\nu$ be a $\sigma$-finite measure on a measurable space $X$ and let $f : X \to [0,\infty]$
be measurable. Write $f\cdot\nu$ for the measure assigning $\int_A f\,d\nu$ to each measurable
set $A$. Then

$$
\frac{d(f\cdot\nu)}{d\nu}(x) = f(x) \qquad \text{for } \nu\text{-almost every } x \in X.
$$

The derivative is the density in a chosen Lebesgue decomposition of $f\cdot\nu$ with respect
to $\nu$. The function $f$ need not be integrable and may take the value $\infty$.

## Sources

- [Mathlib, `MeasureTheory.Measure.rnDeriv_withDensity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L591-L593) and [the definition of the derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L62-L81).
