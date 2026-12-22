# The polygon inequality for a chain of points

Let $d:X\times X\to[0,\infty]$ vanish on the diagonal, be symmetric and satisfy the triangle inequality. Take any sequence $(x_n)$ in $X$ and natural numbers $m\le n$. Then $d(x_m,x_n)\le\sum_{i=m}^{n-1}d(x_i,x_{i+1})$, using extended nonnegative distances and the empty sum when $m=n$.

## Idea

Insert the intermediate points one at a time. Each triangle inequality replaces one direct leg by two legs without decreasing the bound.

## Statements

- [Endpoint distance is at most the chain length (`edist_le_Ico_sum_edist`)](endpoint-distance-is-at-most-the-chain-length.md)

## In Mathlib

- [The same polygon inequality for ordinary real-valued pseudometric distances](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Basic.lean#L30 "dist_le_Ico_sum_dist")
