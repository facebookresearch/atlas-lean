# The dual cone of a set

Let $S$ be any subset of a real Hilbert space $H$. Its **dual cone** is

$$
S^* = \{y\in H : \langle x,y\rangle \ge 0 \text{ for every } x\in S\}.
$$

This is a closed convex cone containing $0$. No convexity or closedness is required of $S$; when $S$ is empty the condition holds for every $y\in H$. The [negative polar cone](../../../../Analysis/convex-analysis-and-variations/moreau-decomposition/polar-cone.md) uses the opposite inequality.

## Sources

- Mathlib: [`ProperCone.innerDual`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Cone/InnerDual.lean#L55 "ProperCone.innerDual").
- Stephen Boyd and Lieven Vandenberghe, [*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge University Press, 2004, §2.6.1, equation (2.19), for cones in Euclidean space.
