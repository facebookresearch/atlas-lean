# Pullback Weil

The pullback of `f : A ⟶ C` and `g : B ⟶ C`: carrier the subalgebra
`AlgHom.pullback f g = {(a, b) | f a = g b}` of `A.carrier × B.carrier`, augmentation
`pullbackAugmentation f g`, `(a, b) ↦ A.augmentation a`, and order `max A.order B.order`.
