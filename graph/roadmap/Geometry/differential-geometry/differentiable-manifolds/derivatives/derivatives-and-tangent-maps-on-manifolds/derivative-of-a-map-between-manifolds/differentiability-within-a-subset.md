# Differentiability at a point within a subset

Let $M$ and $N$ be topological spaces with charts into topological spaces $H$ and $H'$, respectively. Fix models with corners $I:H\to E$ and $J:H'\to F$, where $E$ and $F$ are normed spaces over the same nontrivially normed field $K$.

Fix $f:M\to N$, $S\subseteq M$ and $x\in M$, not necessarily in $S$. Write $\phi$ and $\psi$ for the preferred charts at $x$ and $f(x)$ followed by $I$ and $J$, respectively. Differentiability of $f$ at $x$ within $S$ means that both of the following hold:

1. $f$ is continuous at $x$ when the approaching points are restricted to $S$.
2. At $\phi(x)$, the map $\psi\circ f\circ\phi^{-1}$ has a Fréchet derivative over $K$ within the set of $u\in I(H)$ for which $\phi^{-1}(u)\in S$.

Source: Mathlib, [`MDifferentiableWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L219 "MDifferentiableWithinAt").
