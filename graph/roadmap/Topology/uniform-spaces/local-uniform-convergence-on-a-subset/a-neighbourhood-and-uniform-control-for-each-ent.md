# A neighbourhood and uniform control for each entourage

Let $X$ be a topological space, $Y$ a uniform space, $S\subseteq X$, and $p$ a filter on an index set $I$. A family $(F_i:X\to Y)_{i\in I}$ converges locally uniformly to $f:X\to Y$ on $S$ along $p$ if for every entourage $U$ of $Y$ and $x\in S$ there is a neighbourhood $T$ of $x$ relative to $S$ such that, eventually along $p$, $(f(y),F_i(y))\in U$ for every $y\in T$.

## Sources

Source: Mathlib, [`TendstoLocallyUniformlyOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/LocallyUniformConvergence.lean#L52 "TendstoLocallyUniformlyOn").
