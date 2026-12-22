# Pulling an Lp function back along a product projection

Let $(X,μ)$ and $(Y,ν)$ be measured spaces and $f:X→E$ a function into a topological space $E$ with a continuous extended norm. Suppose $f$ belongs to $L^p(μ)$, meaning it is almost everywhere strongly measurable and its extended $p$-seminorm is finite. If $ν$ is a finite measure, the function $(x,y)↦f(x)$ belongs to $L^p(μ×ν)$ for the same extended nonnegative exponent $p$.

## Idea

The new variable never changes the value of the function, but its total mass enters the integral. An unused coordinate of infinite mass can already destroy integrability for a nonzero constant.

## Statements

- [Adding an unused finite-measure coordinate](adding-an-unused-finite-measure-coordinate.md) — `MeasureTheory.MemLp.comp_fst`.
