# Tensoring two maps takes the Kronecker product of their matrices

Let $f:M\to M'$ and $g:N\to N'$ be linear maps of modules over a commutative ring with finite indexed bases, with decidable equality on the two input basis index sets. In the corresponding tensor-product bases, the matrix of $f\otimes g$ is the Kronecker product of their matrices: the entry at a pair of row indices and a pair of column indices is the product of the corresponding entries for $f$ and $g$.

Source: Mathlib, [`TensorProduct.toMatrix_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Matrix.lean#L42 "TensorProduct.toMatrix_map").
