# The determinant gives the index of a full-rank integer submodule

Let $M$ be an additive abelian group that is free and finitely generated as a $\mathbb Z$-module, and let $N\subseteq M$ be a $\mathbb Z$-submodule. Suppose $(x_i)_{i\in I}$ and $(y_i)_{i\in I}$ are bases of $M$ and $N$ respectively, indexed by the same finite set $I$ with decidable equality. Form the integer matrix $C=(c_{ij})$ from the identities $y_j=\sum_{i\in I}c_{ij}x_i$ in $M$. Then $|\det C|$ is the cardinality of $M/N$, that is, the index $[M:N]$.

## Sources

- K. Conrad, [*Modules over a PID*](https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf), PDF of 11 November 2026, Theorem 5.19, pp. 18–20, with both bases numbered from 1 to the common rank. The declaration uses any common finite index set.
- Pinned Mathlib: [Submodule.natAbs_det_basis_change](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/Finite/CardQuotient.lean#L84 "Submodule.natAbs_det_basis_change").
