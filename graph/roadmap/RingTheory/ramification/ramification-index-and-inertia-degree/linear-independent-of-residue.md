# Linear Independent of residue

Let `O` be a discrete valuation ring with residue field `k`, and `O'` a local domain with an
injective local ring homomorphism `algebraMap O O'`. If `x : ι → O'` has residues
`residue O' (x i)` linearly independent over `k` (for the `k`-module structure of the residue field
of `O'` induced by `O → O'`), then `x` is linearly independent over `O`. The index type `ι` is
arbitrary. This is Mathlib's `Module.IsLocalRing.linearIndependent_of_flat`, since `O'` is
torsion-free, hence flat, over `O`, and the residues factor through `k ⊗[O] O'`.
