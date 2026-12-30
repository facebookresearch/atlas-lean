# Distance to a nonempty set and intersection with an open ball

Let $(X,d)$ be a pseudometric space, $S\subseteq X$ a nonempty set, $x\in X$ and $r\in\mathbb R$. Write $d(x,S)=\inf_{y\in S}d(x,y)$. Then

$$
d(x,S)<r\quad\Longleftrightarrow\quad \exists y\in S,\ d(x,y)<r.
$$

The right side says that $S$ meets the [open ball](../metric-open-ball.md) of radius $r$ about $x$. Both sides are false for $r\le 0$.

## Sources

- The Mathlib Community, *mathlib4*, [`Metric.infDist_lt_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L515-L516), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
