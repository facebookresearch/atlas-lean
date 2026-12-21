# A diffeology on a set

A diffeology on a set $X$ specifies, for every integer $n\geq 0$, which maps $p:\mathbb R^n\to X$ are **plots**. The space $\mathbb R^0$ is a single point. The choices satisfy three conditions:

1. For every $x\in X$ and every $n$, the constant map with value $x$ is a plot.
2. If $p:\mathbb R^n\to X$ is a plot and $f:\mathbb R^m\to\mathbb R^n$ is $C^\infty$, then $p\circ f$ is a plot, for every $m\geq 0$.
3. Let $p:\mathbb R^n\to X$ be any map. Suppose every $a\in\mathbb R^n$ has an open neighbourhood $U$ such that $p\circ f$ is a plot for every $m\geq 0$ and every $C^\infty$ map $f:\mathbb R^m\to\mathbb R^n$ whose image lies in $U$. Then $p$ is a plot.

The data also include a topology on $X$: a subset $V\subseteq X$ is open in it if and only if $p^{-1}(V)$ is open in $\mathbb R^n$ for every plot $p:\mathbb R^n\to X$, in every dimension.

Source: Mathlib, [`DiffeologicalSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Diffeology/Basic.lean#L159 "DiffeologicalSpace").
