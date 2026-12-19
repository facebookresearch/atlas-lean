# One radius for a whole family

Let $(X,d_X)$ and $(Y,d_Y)$ be pseudometric spaces, $x_0\in X$, and $(F_i:X\to Y)_{i\in I}$ a family of maps. The family is equicontinuous at $x_0$ exactly when for each real $\varepsilon>0$ some real $\delta>0$ satisfies the following: whenever $d_X(x,x_0)<\delta$, one has $d_Y(F_i(x_0),F_i(x))<\varepsilon$ for every $i\in I$.

## Sources

Source: Mathlib, [`Metric.equicontinuousAt_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Equicontinuity.lean#L54 "Metric.equicontinuousAt_iff").
