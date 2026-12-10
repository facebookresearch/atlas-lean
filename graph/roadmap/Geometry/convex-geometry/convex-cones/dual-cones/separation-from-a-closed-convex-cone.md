# Separating a point from a closed convex cone

Let $C$ be a closed convex cone containing $0$ in a real Hilbert space $H$, and let $b\in H$ lie outside $C$. There exists a vector $y\in H$ such that

$$
\langle x,y\rangle\ge 0\quad\text{for every }x\in C,
\qquad \langle b,y\rangle<0.
$$

Thus the closed half-space with inward normal $y$ and boundary through the origin contains $C$ but not $b$.

## Sources

- Mathlib: [`ProperCone.hyperplane_separation'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Cone/InnerDual.lean#L96 "ProperCone.hyperplane_separation'").
