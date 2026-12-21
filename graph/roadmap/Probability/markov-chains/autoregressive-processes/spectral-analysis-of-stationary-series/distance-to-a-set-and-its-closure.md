# Distance to a set and its closure

Let $(X,d)$ be a pseudometric space, $S \subseteq X$ and $x \in X$. Write $d(x,S) = \inf_{s \in S} d(x,s)$ for nonempty $S$, with $d(x,\varnothing) = 0$. Then

$$
d(x,\overline{S}) = d(x,S),
$$

where $\overline{S}$ is the closure of $S$ in $X$.

Source: Mathlib, [`Metric.infDist_closure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L566).
