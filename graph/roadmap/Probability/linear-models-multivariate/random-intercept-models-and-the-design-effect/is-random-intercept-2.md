# A balanced plate-effect design is a random-intercept model

With cells indexed by
`(plate, slot)`, at least one plate, at least one slot and a common cell variance `s2`, the counts
have the random-intercept covariance of `Pseudobulk` with plate variance `σ_b² = c² v` and residual
variance `σ_e² = s2 - c² v ≥ 0`.
