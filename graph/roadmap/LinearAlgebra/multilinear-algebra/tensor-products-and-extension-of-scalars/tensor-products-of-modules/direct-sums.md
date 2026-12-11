# Tensoring distributes over an indexed direct sum

Let $R$ be a commutative semiring and $S$ a semiring with an $R$-algebra structure. Let $M$ be an $S$-semimodule with its restricted $R$-action, and let $(N_i)_{i\in I}$ be $R$-semimodules indexed by a set $I$. There is an $S$-linear isomorphism with the indicated action:

$$
M\otimes_R\left(\bigoplus_{i\in I} N_i\right)\longrightarrow
\bigoplus_{i\in I}(M\otimes_R N_i),\qquad
x\otimes(y_i)_{i\in I}\longmapsto (x\otimes y_i)_{i\in I}.
$$

The tuple $(y_i)_{i\in I}$ has finite support; the index set need not be finite and may be empty.

## Sources

- Keith Conrad, *Tensor Products*, PDF of 25 September 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf>, Theorem 5.4 and its proof, pp. 26–27 (states it for modules over a commutative ring, with $S=R$).
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.directSumRight`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/DirectSum/TensorProduct.lean#L74 "TensorProduct.directSumRight"), [`TensorProduct.directSumRight_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/DirectSum/TensorProduct.lean#L145 "TensorProduct.directSumRight_tmul").
