# Alg Hom eq comp augment Right of is Reduced

Let `ε : W →ₐ[R] R` have kernel contained in the nilradical of `W`. Every algebra map
`f : A ⊗[R] W →ₐ[R] C` to a reduced algebra `C` satisfies
`f = (f.comp includeLeft).comp (augmentRight ε)`, that is,
`f (a ⊗ₜ w) = ε w • f (a ⊗ₜ 1)`.
