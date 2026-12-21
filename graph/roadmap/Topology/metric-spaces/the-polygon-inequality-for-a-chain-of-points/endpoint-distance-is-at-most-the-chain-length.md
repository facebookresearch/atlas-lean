# Endpoint distance is at most the chain length

Let $d:X\times X\to[0,\infty]$ vanish on the diagonal, be symmetric and satisfy the triangle inequality. Take any sequence $(x_n)$ in $X$ and natural numbers $m\le n$. Then $d(x_m,x_n)\le\sum_{i=m}^{n-1}d(x_i,x_{i+1})$, using extended nonnegative distances and the empty sum when $m=n$.

## Sources

Source: Mathlib, [`edist_le_Ico_sum_edist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/Basic.lean#L37 "edist_le_Ico_sum_edist").
