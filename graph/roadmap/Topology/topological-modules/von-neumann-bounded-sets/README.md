# Von Neumann bounded sets

Let a seminormed ring $R$ act by scalars on a topological space $E$ with a distinguished point $0$. A set $S\subseteq E$ is von Neumann bounded if each neighbourhood $V$ of zero absorbs $S$: for some real threshold $r$, every scalar $a$ with $\lVert a\rVert\ge r$ satisfies $S\subseteq a\cdot V$. The threshold can depend on $V$ but not on a point of $S$. If the norms of elements of $R$ are bounded (for instance the trivial norm on a field), a threshold above all of them leaves no scalar to test, so every subset of $E$ is von Neumann bounded; the empty set is bounded for every $R$.

## Idea

This measures size using the space's own neighbourhoods rather than one chosen norm. In several coordinate directions, the same scalar must cover the whole set for the chosen neighbourhood test.

## Statements

- [Absorption of a set by every zero neighbourhood (`Bornology.IsVonNBounded`)](absorption-of-a-set-by-every-zero-neighbourhood.md)

## In Mathlib

- [Continuity from preservation of von Neumann bounded sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/ContinuousOfBounded.lean#L125 "LinearMap.continuous_of_locally_bounded"): let $E$ be a first-countable topological vector space over a nontrivially normed field $k$, and let $F$ be a vector space over a normed field $l$ whose underlying additive group is a topological group. If $\sigma:k\to l$ is an isometric ring homomorphism, a $\sigma$-semilinear map $E\to F$ is continuous whenever it sends every $k$-bounded set to an $l$-bounded set in the von Neumann sense.
