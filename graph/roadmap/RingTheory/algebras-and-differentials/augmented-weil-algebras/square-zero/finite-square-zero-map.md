# Finite Square Zero Map

For a `𝕜`-linear map `f : (Fin r → 𝕜) →ₗ[𝕜] (Fin s → 𝕜)`, the morphism
`finiteSquareZero 𝕜 r ⟶ finiteSquareZero 𝕜 s` whose algebra map sends `ULift.up z` to
`ULift.up (TrivSqZeroExt.map f z)`, that is, `(a, v) ↦ (a, f v)`.
