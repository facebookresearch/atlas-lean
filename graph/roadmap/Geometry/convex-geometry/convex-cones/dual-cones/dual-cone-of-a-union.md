# The dual cone of a union

Let $(S_i)_{i\in I}$ be any family of subsets of a real Hilbert space $H$. Taking the [dual cone](dual-cone-of-a-set.md) turns the union into an intersection:

$$
\left(\bigcup_{i\in I} S_i\right)^* = \bigcap_{i\in I} S_i^*.
$$

If $I$ is empty, both sides are $H$.

## Sources

- Mathlib: [`ProperCone.innerDual_iUnion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Cone/InnerDual.lean#L85 "ProperCone.innerDual_iUnion").
