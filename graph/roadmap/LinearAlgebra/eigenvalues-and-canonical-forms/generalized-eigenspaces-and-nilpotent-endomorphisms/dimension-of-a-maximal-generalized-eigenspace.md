# Dimension of a maximal generalized eigenspace

Let $K$ be a field, $V$ a finite-dimensional vector space over $K$ and $T : V \to V$ a $K$-linear map, with identity $I$ on $V$. For $\mu \in K$, the maximal generalized eigenspace of $T$ at $\mu$ is

$$
G_\mu = \{x \in V : (T - \mu I)^k x = 0 \text{ for some integer } k \ge 0\}.
$$

Its dimension is the multiplicity of $\mu$ as a root of the characteristic polynomial $\chi_T$ of $T$:

$$
\dim_K G_\mu = \operatorname{mult}_\mu \chi_T .
$$

The statement covers every $\mu \in K$, including values that are not eigenvalues of $T$.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`LinearMap.finrank_maxGenEigenspace_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Zero.lean#L199-L200 "LinearMap.finrank_maxGenEigenspace_eq"), with the [module assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Zero.lean#L34-L36).
