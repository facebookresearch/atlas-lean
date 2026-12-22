# Zeros across strictly lower block labels

Given a square matrix with zero entries available and a function assigning its indices labels in a type with a strict comparison, block triangularity means that entry $(i,j)$ vanishes whenever the block label of column $j$ is strictly below the block label of row $i$.

Source: Mathlib, [`Matrix.BlockTriangular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Block.lean#L61 "Matrix.BlockTriangular").
