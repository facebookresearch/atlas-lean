# Absorption of a set by every zero neighbourhood

Let a seminormed ring $R$ act by scalars on a topological space $E$ with a distinguished point $0$. A set $S\subseteq E$ is von Neumann bounded if each neighbourhood $V$ of zero absorbs $S$: for some real threshold $r$, every scalar $a$ with $\lVert a\rVert\ge r$ satisfies $S\subseteq a\cdot V$. The threshold can depend on $V$ but not on a point of $S$. If the norms of elements of $R$ are bounded (for instance the trivial norm on a field), a threshold above all of them leaves no scalar to test, so every subset of $E$ is von Neumann bounded; the empty set is bounded for every $R$.

## Sources

Source: Mathlib, [`Bornology.IsVonNBounded`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Bounded.lean#L60 "Bornology.IsVonNBounded").
