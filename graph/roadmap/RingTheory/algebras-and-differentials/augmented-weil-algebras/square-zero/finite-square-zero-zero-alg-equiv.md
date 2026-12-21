# Finite Square Zero Zero Alg Equiv

The algebra equivalence
`ULift.{u} (TrivSqZeroExt 𝕜 (Fin 0 → 𝕜)) ≃ₐ[𝕜] ULift.{u} 𝕜` from the carrier of
`finiteSquareZero 𝕜 0` to that of `trivialScalar 𝕜`: it sends `z` to `ULift.up z.down.fst`, and
its inverse sends `x` to `ULift.up (TrivSqZeroExt.inl x.down)`.
