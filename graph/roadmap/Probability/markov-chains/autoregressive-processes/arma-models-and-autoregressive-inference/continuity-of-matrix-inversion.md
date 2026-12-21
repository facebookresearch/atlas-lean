# Continuity of matrix inversion

Let $R$ be a commutative topological ring with identity. For $r \in R$, let
$j(r)$ be the inverse of $r$ if $r$ is a unit and zero otherwise. Let $I$ be a
finite set with decidable equality, possibly empty, and give $R^{I \times I}$
the product topology. For $B \in R^{I \times I}$, write
$B^{-1} = j(\det B)\operatorname{adj}(B)$, where $\operatorname{adj}(B)$ is
the adjugate of $B$.

If $A \in R^{I \times I}$ and $j$ is continuous at $\det A$, then the map
$B \mapsto B^{-1}$ is continuous at $A$.

Source: Mathlib, [`continuousAt_matrix_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Matrix.lean#L246 "continuousAt_matrix_inv").
