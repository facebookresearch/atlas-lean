# The array result equals the matrix determinant

If an array over a commutative ring has exactly $n^2$ entries, Bird's algorithm applied to that array at size $n$ equals the determinant of the $n$-by-$n$ matrix formed by reading it in row-major order.

Source: Mathlib, [`BirdDet.det_eq_birdDet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Bird/Correctness.lean#L303 "BirdDet.det_eq_birdDet").
