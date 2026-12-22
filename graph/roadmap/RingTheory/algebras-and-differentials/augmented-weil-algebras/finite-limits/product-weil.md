# Product Weil

The product of `A` and `B`: the pullback of `toScalarCoefficient 𝕜 A` and
`toScalarCoefficient 𝕜 B`, with carrier
`{(a, b) | ULift.up (A.augmentation a) = ULift.up (B.augmentation b)}`, augmentation
`(a, b) ↦ A.augmentation a` and order `max A.order B.order`.
