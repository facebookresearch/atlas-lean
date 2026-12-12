# Interchanging the two factors of a tensor product

Let $R$ be a commutative semiring. For $R$-semimodules $M$ and $N$, there is an $R$-linear isomorphism from $M\otimes_R N$ onto $N\otimes_R M$ that sends $x\otimes y$ to $y\otimes x$ for all $x\in M$ and $y\in N$.

## Sources

- Keith Conrad, *Tensor Products*, PDF of 25 September 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf>, Theorem 5.1, p. 23 (states it for modules over a commutative ring).
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (8.6)(1), p. 49 (states it for modules over a commutative ring).
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L264 "TensorProduct.comm"), [`TensorProduct.comm_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L269 "TensorProduct.comm_tmul").
