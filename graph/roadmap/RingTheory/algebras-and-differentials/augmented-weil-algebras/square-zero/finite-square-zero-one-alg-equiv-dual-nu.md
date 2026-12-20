# Finite Square Zero One Alg Equiv Dual Number

The algebra equivalence from the carrier `ULift.{u} (TrivSqZeroExt 𝕜 (Fin 1 → 𝕜))` of
`finiteSquareZero 𝕜 1` to `DualNumber 𝕜`, in the universe of `𝕜`: it sends `z` to the dual
number with `fst = z.down.fst` and `snd = z.down.snd 0`, and its inverse sends `x` to
`ULift.up (x.fst, fun _ ↦ x.snd)`.
