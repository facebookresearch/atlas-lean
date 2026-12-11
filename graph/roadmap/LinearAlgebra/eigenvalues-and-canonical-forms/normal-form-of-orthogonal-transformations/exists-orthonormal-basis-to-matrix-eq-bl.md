# Matrix form of an orthogonal transformation

For a linear isometry `T` of a
finite-dimensional real inner product space `V` there are:
* a decomposition `W : Fin k → Submodule ℝ V` of `V` into rotation blocks of `T`, of dimensions
  `d i ∈ {1, 2}`;
* a monotone family of angles `θ i = T.rotationBlockAngle (W i)`, with `θ i ∈ {0, π}` when
  `d i = 1` and `0 < θ i < π` when `d i = 2`, whose multiset is `T.torsionAngles`;
* an orthonormal basis `b` of `V` indexed by `Σ i, Fin (d i)`, with `b ⟨i, j⟩ ∈ W i`, and
  matrices `R i` with `Matrix.IsRotationBlockMatrix (θ i) (R i)`,

such that the matrix of `T` in the basis `b` is `Matrix.blockDiagonal' R`.
