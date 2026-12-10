# A product basis for the tensor product of free modules

Let $R$ be a commutative ring with identity. Let $(e_i)_{i\in I}$ be a basis of the free $R$-module $F$, and let $(v_j)_{j\in J}$ be a basis of the free $R$-module $V$. Then $F\otimes_R V$ is free with basis indexed by $I\times J$, whose vector at $(i,j)$ is $e_i\otimes v_j$. Neither basis is required to be finite.

## Sources

- Keith Conrad, *Tensor Products*, PDF of 25 September 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf>, Theorem 4.9, pp. 16–17.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Module.Basis.tensorProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basis.lean#L40 "Module.Basis.tensorProduct"), [`Module.Basis.tensorProduct_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basis.lean#L48 "Module.Basis.tensorProduct_apply").
