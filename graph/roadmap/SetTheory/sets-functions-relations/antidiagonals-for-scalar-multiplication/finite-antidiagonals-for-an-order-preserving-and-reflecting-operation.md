# Finite antidiagonals for an order-preserving and reflecting operation

Let $G$ and $P$ be partially ordered sets with an operation $G\times P\to P$, written $(g,x)\mapsto g\mathbin{\bullet}x$. Suppose that for all $g,h\in G$ and $x,y\in P$,

$$
g\mathbin{\bullet}x\le g\mathbin{\bullet}y\iff x\le y,
\qquad
g\mathbin{\bullet}x\le h\mathbin{\bullet}x\iff g\le h.
$$

Let $S\subseteq G$ and $T\subseteq P$ be partially well ordered: every sequence $(z_i)_{i\in\mathbb N}$ in either set has indices $i<j$ with $z_i\le z_j$. For every $a\in P$, the [antidiagonal](definition-of-antidiagonals-for-scalar-multiplic.md)

$$
\{(g,x)\in S\times T:g\mathbin{\bullet}x=a\}
$$

is finite.

## Sources

- Mathlib, [`Set.SMulAntidiagonal.finite_of_isPWO`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/SMulAntidiagonal.lean#L96-L108 "Set.SMulAntidiagonal.finite_of_isPWO").
