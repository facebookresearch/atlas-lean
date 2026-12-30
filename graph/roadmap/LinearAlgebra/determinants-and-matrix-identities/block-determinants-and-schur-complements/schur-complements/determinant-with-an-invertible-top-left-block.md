# Determinant with an invertible top left block

Let $R$ be a commutative ring with identity and $I,J$ finite index sets.
Let $A,B,C,D$ be matrices over $R$ indexed respectively by $I\times I$,
$I\times J$, $J\times I$ and $J\times J$. If $A$ is invertible over $R$, then

$$
\det\begin{pmatrix}A&B\\ C&D\end{pmatrix}
=\det(A)\det(D-CA^{-1}B).
$$

The block matrix uses the disjoint union of $I$ and $J$ for both axes.
Either set may be empty, with the empty determinant equal to $1$.

## Sources

- Mathlib, [`Matrix.det_fromBlocks₁₁`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean#L366-L372).
