# Dual cones reverse inclusion

Let $S$ and $T$ be subsets of a real Hilbert space $H$, with $T\subseteq S$. Their [dual cones](dual-cone-of-a-set.md) satisfy $S^*\subseteq T^*$: a vector with nonnegative inner product against every point of $S$ has nonnegative inner product against every point of $T$. Neither set needs to be a cone.

## Sources

- Mathlib: [`ProperCone.innerDual_le_innerDual`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Cone/InnerDual.lean#L69 "ProperCone.innerDual_le_innerDual").
- Stephen Boyd and Lieven Vandenberghe, [*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge University Press, 2004, §2.6.1 and exercise 2.31(b), for cones in Euclidean space.
