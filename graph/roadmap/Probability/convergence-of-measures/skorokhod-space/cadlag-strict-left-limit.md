# Càdlàg functions tend to their strict left limits

Let $X$ be a linearly ordered set with its order topology and $Y$ a topological
space. Suppose $f:X\to Y$ is càdlàg: at each $t\in X$, $f(s)$ tends to $f(t)$
as $s\to t$ with $s>t$ and has a limit as $s\to t$ with $s<t$.

For every $t\in X$, $f(s)$ tends to the chosen
[strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)
$f(t-)$ as $s\to t$ with $s<t$. No uniqueness of limits is assumed. If some
neighbourhood of $t$ contains no point below $t$, the convention is $f(t-)=f(t)$
and the convergence assertion is vacuous.

## Sources

- Mathlib, `IsCadlag.tendsto_nhdsLT_leftLim`, in `Mathlib.Topology.Order.Cadlag`.
