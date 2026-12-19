# Tensoring a module with a quotient of its base ring

Let $R$ be a commutative ring with identity. Let $I$ be an ideal of $R$ and let $M$ be an $R$-module. Write $IM$ for the submodule of finite sums of elements $am$ with $a\in I$ and $m\in M$. There is an $R$-linear isomorphism

$$
(R/I)\otimes_R M\longrightarrow M/IM,\qquad (r+I)\otimes m\longmapsto rm+IM.
$$

## Sources

- Keith Conrad, *Tensor Products*, PDF of 25 September 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf>, Theorem 4.5, p. 15 (the quotient isomorphism).
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (8.16)(1), p. 51, which poses the quotient isomorphism as an exercise. Its solution on p. 186 obtains the map on pure tensors from the multiplication isomorphism.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.quotTensorEquivQuotSMul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Quotient.lean#L151 "TensorProduct.quotTensorEquivQuotSMul"), [`TensorProduct.quotTensorEquivQuotSMul_mk_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Quotient.lean#L167 "TensorProduct.quotTensorEquivQuotSMul_mk_tmul").
