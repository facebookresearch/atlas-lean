# Finite-dimensional subspaces are complete

Let $\mathbb K$ be a complete nontrivially normed field, for instance $\mathbb R$ or $\mathbb C$, and $E$ a vector space over $\mathbb K$ carrying a Hausdorff uniform structure for which the additive group is uniform (subtraction is uniformly continuous) and scalar multiplication $\mathbb K \times E \to E$ is continuous, for instance a normed space over $\mathbb K$. Then every finite-dimensional subspace $s$ of $E$ is complete as a subset of $E$: every Cauchy filter on $E$ that contains $s$ converges to a point of $s$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Submodule.isComplete_of_finiteDimensional`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L551 "Submodule.isComplete_of_finiteDimensional").
