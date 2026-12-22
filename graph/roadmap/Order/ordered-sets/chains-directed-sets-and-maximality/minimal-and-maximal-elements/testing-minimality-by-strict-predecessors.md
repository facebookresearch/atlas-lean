# Testing minimality by strict predecessors

Let $X$ be a preorder, $P$ a predicate on $X$, and $x\in X$. Say $x$ is minimal for $P$ if $P(x)$ holds and each $y$ with $P(y)$ and $y\le x$ satisfies $x\le y$. This is equivalent to $P(x)$ holding while $P(y)$ fails for every $y<x$, where $y<x$ means $y\le x$ but not $x\le y$.

## Sources

- Mathlib, [`minimal_iff_forall_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Minimal.lean#L153 "minimal_iff_forall_lt").
