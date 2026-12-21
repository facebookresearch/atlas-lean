# The universal property of the tensor product of modules

Let $\sigma:R\to S$ be a homomorphism of commutative semirings, let $M,N$ be $R$-semimodules and let $P$ be an $S$-semimodule. There is an $S$-linear isomorphism from maps $b:M\times N\to P$ that are $\sigma$-semilinear in each argument to $\sigma$-semilinear maps $u:M\otimes_R N\to P$, with pointwise operations. It sends $b$ to the unique $u$ with $u(m\otimes n)=b(m,n)$ for every $m\in M,n\in N$; the inverse evaluates $u$ on pure tensors.

## Remarks

For a commutative ring $S=R$ and $\sigma$ the identity, Altman and Kleiman, (8.3.1), display the inverse map; Conrad, Definition 3.1, gives the corresponding unique factorisation.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Chapter 8, (8.1)–(8.3), p. 48, especially (8.3.1).
- Keith Conrad, *Tensor Products*, PDF of 25 September 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf>, Definition 3.1, p. 5.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.lift.equiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L187 "TensorProduct.lift.equiv"), [`TensorProduct.lift.equiv_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L192 "TensorProduct.lift.equiv_apply"), [`TensorProduct.lift.equiv_symm_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L197 "TensorProduct.lift.equiv_symm_apply").
