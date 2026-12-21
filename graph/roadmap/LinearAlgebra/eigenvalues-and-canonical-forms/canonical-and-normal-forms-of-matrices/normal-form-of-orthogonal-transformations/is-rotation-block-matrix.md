# Is Rotation Block Matrix

`Matrix.IsRotationBlockMatrix θ R` says that the entries of `R : Matrix (Fin d) (Fin d) ℝ` are
`cos θ` on the diagonal, `-sin θ` at `(0, 1)`, `sin θ` at `(1, 0)` and `0` elsewhere. It is used
for `d = 1`, where `R = !![cos θ]`, and `d = 2`, where `R = !![cos θ, -sin θ; sin θ, cos θ]`.
