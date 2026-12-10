# The dual cone of a singleton

Let $x$ belong to a real Hilbert space $H$. The [dual cone](dual-cone-of-a-set.md) of $\{x\}$ is the inverse image of the nonnegative real axis under the functional $y\mapsto\langle x,y\rangle$:

$$
\{x\}^* = \{y\in H : \langle x,y\rangle\ge 0\}.
$$

For $x\ne 0$ this is the closed half-space with inward normal $x$ and boundary through the origin. For $x=0$ it is all of $H$.

## Sources

- Mathlib: [`ProperCone.innerDual_singleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Cone/InnerDual.lean#L74 "ProperCone.innerDual_singleton").
