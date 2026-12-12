# Full-rank lattice

Let $K$ be a normed field, let $E$ be a normed space over $K$, and let $L\le E$ be a $\mathbb Z$-submodule, an additive subgroup, that is discrete in the subspace topology. The subgroup $L$ is a **$\mathbb Z$-lattice of $E$ over $K$** when the $K$-linear span of $L$ is all of $E$.

For $K=\mathbb R$ and a finite-dimensional real normed space $E$, a discrete subgroup $L$ spans $E$ over $\mathbb R$ exactly when its $\mathbb Z$-rank is $\dim_{\mathbb R}E$, by [a discrete subgroup is a lattice iff it has full rank](../../discrete-subgroups-of-euclidean-space/discrete-full-rank-iff-is-zlattice.md). So the $\mathbb Z$-lattices of $\mathbb R^n$ over $\mathbb R$ are the full-rank lattices of $\mathbb R^n$: the discrete additive subgroups of $\mathbb R^n$ of $\mathbb Z$-rank $n$, which are those that span $\mathbb R^n$ over $\mathbb R$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `IsZLattice` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/ZLattice/Basic.lean>, a class whose argument `DiscreteTopology L` is part of the hypothesis.
