# Augmented Weil Algebra

An augmented Weil algebra over a field `𝕜`: a commutative `𝕜`-algebra `carrier`, with
underlying type in `Type (max u v)`, that is finite as a `𝕜`-module, together with an
augmentation `augmentation : carrier →ₐ[𝕜] 𝕜` and a natural number `order` such that
`RingHom.ker augmentation ^ (order + 1) = ⊥`. The bound `order` is data and need not be the
least such bound.
