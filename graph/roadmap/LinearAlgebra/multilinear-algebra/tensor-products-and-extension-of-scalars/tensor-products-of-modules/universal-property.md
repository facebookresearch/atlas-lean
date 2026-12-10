# The universal property of the tensor product of modules

Let $R$ be a commutative ring with identity. For $R$-modules $M,N,P$, write $m\otimes n$ for the image of $(m,n)$ under the canonical bilinear map to $M\otimes_R N$. Composition with this map gives an isomorphism of $R$-modules

$$
\operatorname{Hom}_R(M\otimes_R N,P)\longrightarrow \operatorname{Bil}_R(M,N;P),
\qquad u\longmapsto ((m,n)\mapsto u(m\otimes n)).
$$

Here the target consists of maps $M\times N\to P$ that are $R$-linear in each argument, with operations taken pointwise. Equivalently, for each such map $b$ there is exactly one linear $u$ satisfying $u(m\otimes n)=b(m,n)$ for all $m,n$.

## Remarks

The Mathlib equivalence is oriented from bilinear maps to maps out of the tensor product; the displayed map is its inverse with the identity homomorphism on the scalars.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Chapter 8, (8.1)–(8.3), p. 48, especially (8.3.1).
- Keith Conrad, *Tensor Products*, PDF of 25 September 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf>, Definition 3.1, p. 5.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.lift.equiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L187 "TensorProduct.lift.equiv"), [`TensorProduct.lift.equiv_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L192 "TensorProduct.lift.equiv_apply"), [`TensorProduct.lift.equiv_symm_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L197 "TensorProduct.lift.equiv_symm_apply").
