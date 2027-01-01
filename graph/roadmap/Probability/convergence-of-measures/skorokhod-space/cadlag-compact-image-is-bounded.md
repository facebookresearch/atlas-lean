# Càdlàg functions are bounded on compact sets

Let $X$ be a topological space with a linear order and $(Y,d)$ a pseudometric
space. Suppose $f:X\to Y$ is càdlàg: at each $t\in X$, $f(s)$ tends to $f(t)$
as $s\to t$ with $s>t$ and has a limit as $s\to t$ with $s<t$. Both limits
use the given topology on $X$, which need not be the order topology.

For every compact $K\subseteq X$, the image $f(K)$ is bounded: there is a real
$M\ge 0$ such that $d(f(s),f(t))\le M$ for all $s,t\in K$.

## Sources

- Mathlib, `isBounded_image_of_isCadlag_of_isCompact`, in `Mathlib.Topology.Order.Cadlag`.
