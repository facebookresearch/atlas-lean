# An arbitrary intersection of closed sets is closed

Let $X$ be a topological space. For any index set $I$, let $(F_i)_{i\in I}$ be a family of [closed subsets](closed-set.md) of $X$. Then

$$
\bigcap_{i\in I} F_i
$$

is closed in $X$. The index set may be empty, in which case the intersection is $X$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isClosed_iInter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Basic.lean#L159 "isClosed_iInter").
