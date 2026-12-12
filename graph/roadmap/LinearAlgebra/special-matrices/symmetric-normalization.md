# Symmetric normalization by row sums

For a real square matrix `H` with row sums
`d x = ∑_y H x y`, the matrix with entries `N x y = d(x)^{-1/2} H x y d(y)^{-1/2}`, that is
`D^{-1/2} H D^{-1/2}` with `D = diag d`. It is intended for row sums `d x > 0`; with Lean's
conventions `√t = 0` for `t ≤ 0` and `0⁻¹ = 0`, a row or column whose sum is not positive is
zero.
