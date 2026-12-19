# A product basis for the tensor product of free modules

Let $R$ be a commutative semiring and $S$ a semiring with an $R$-algebra structure. Let $F$ be an $S$-semimodule with its restricted $R$-action, and let $V$ be an $R$-semimodule. Given an $S$-basis $(e_i)_{i\in I}$ of $F$ and an $R$-basis $(v_j)_{j\in J}$ of $V$, the family $(e_i\otimes v_j)_{(i,j)\in I\times J}$ is an $S$-basis of $F\otimes_R V$. Neither index set need be finite.

## Remarks

Conrad, Theorem 4.9 (pp. 16–17), treats the case $S=R$ for a commutative ring.

## Sources

- Keith Conrad, *Tensor Products*, PDF of 25 September 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf>, Theorem 4.9, pp. 16–17.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Module.Basis.tensorProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basis.lean#L40 "Module.Basis.tensorProduct"), [`Module.Basis.tensorProduct_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basis.lean#L48 "Module.Basis.tensorProduct_apply").
