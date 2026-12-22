# The pullback sigma-algebra on the exponent-tagged copy

Let $X$ be a measurable space and $p\in[0,\infty]$. Mathlib’s $\mathrm{WithLp}(p,X)$ is a copy of $X$ tagged with $p$; it is not a quotient of functions modulo almost-everywhere equality. Its measurable structure is the pullback from $X$ by the map forgetting the tag: a set in the copy is measurable precisely when it is the inverse image of a measurable subset of $X$. The definition is unchanged at $p=0$ and $p=\infty$ and also applies when $X$ is empty.

Source: Mathlib, [`WithLp.measurableSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/MeasurableSpace.lean#L29 "WithLp.measurableSpace").
