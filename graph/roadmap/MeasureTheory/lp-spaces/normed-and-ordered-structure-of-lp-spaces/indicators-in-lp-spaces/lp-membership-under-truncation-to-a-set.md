# $L^p$ membership under truncation to a set

Let $(X,\mathcal M,\mu)$ be a measure space, $0\le p\le\infty$, and $E$ an additive monoid with a topology and a continuous extended seminorm $N:E\to[0,\infty]$. Thus $N(0)=0$ and $N(x+y)\le N(x)+N(y)$.

Suppose $f:X\to E$ is almost everywhere strongly measurable and has finite extended $L^p(\mu)$ seminorm. If $S\subseteq X$ agrees almost everywhere with a measurable set, then the function equal to $f$ on $S$ and zero off $S$ also has these two properties. No bound on $\mu(S)$ is required.

For an almost everywhere strongly measurable function the seminorm is zero at $p=0$, the essential supremum of $N(f)$ at $p=\infty$, and $\bigl(\int_X N(f(x))^p\,d\mu(x)\bigr)^{1/p}$ otherwise.

## Sources

- Mathlib, [`MeasureTheory.MemLp.indicator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/Indicator.lean#L150 "MeasureTheory.MemLp.indicator").
