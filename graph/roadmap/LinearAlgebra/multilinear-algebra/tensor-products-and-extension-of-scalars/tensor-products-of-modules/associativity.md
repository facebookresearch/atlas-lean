# Reassociating a tensor product of three modules

Let $R$ be a commutative semiring. Suppose $L,M,N$ are $R$-semimodules. There is an $R$-linear isomorphism

$$
(L\otimes_R M)\otimes_R N \longrightarrow L\otimes_R(M\otimes_R N)
$$

that takes $(x\otimes y)\otimes z$ to $x\otimes(y\otimes z)$ for each $x\in L$, $y\in M$, and $z\in N$.

## Sources

- Keith Conrad, *Tensor Products*, PDF of 25 September 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf>, Theorem 5.2, p. 24 (states it for modules over a commutative ring).
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.assoc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L144 "TensorProduct.assoc"), [`TensorProduct.assoc_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L154 "TensorProduct.assoc_tmul").
