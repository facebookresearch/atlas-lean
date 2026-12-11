# Linearly stable fixed point

**Linearly stable fixed point** (Mehta, Panageas and Piliouras 2015, Definition 8). The
point `r` is linearly stable for the discrete replicator dynamics of the coordination game
`(B, B)` when every eigenvalue of its Jacobian on the tangent space of `Δ_M × Δ_N`, every complex
root of the characteristic polynomial of `tangentJacobian B r`, has modulus at most `1`; it is
linearly unstable otherwise, when some eigenvalue has modulus greater than `1`. Where
`xᵀ B y ≠ 0` at `r`, that characteristic polynomial is the one of the Jacobian
`chartJacobian B r i₀ j₀` of the map in the affine chart that drops the coordinates `i₀` and `j₀`,
for every `i₀` and `j₀` (`charpoly_chartJacobian`), as in the source.
