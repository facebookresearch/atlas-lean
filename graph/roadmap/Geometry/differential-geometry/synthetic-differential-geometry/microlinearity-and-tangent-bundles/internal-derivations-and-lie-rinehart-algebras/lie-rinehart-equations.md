# Lie Rinehart Equations

For a commutative ring object `A` and an internal `A`-module `L`, the laws of an internal
Lie–Rinehart ring (`IsLieRinehartRing`) on `bracket` and `anchor`, each stated once as an
equality of morphisms out of the product of its variables. With `x = fst ≫ fst`, `y = fst ≫ snd`
and `z = snd` the three projections of a triple product, they read: on `(L ⊗ L) ⊗ L`,
`⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆`, `⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆` and
`⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`; on `L`, `⁅𝟙, 𝟙⁆ = 0`; on `(L ⊗ L) ⊗ A`,
`(x + y)(z) = x(z) + y(z)`, `x(y(z)) = ⁅x, y⁆(z) + y(x(z))` and
`⁅x, z • y⁆ = z • ⁅x, y⁆ + x(z) • y`; on `(L ⊗ A) ⊗ A`, `x(y + z) = x(y) + x(z)` and
`x(y * z) = y * x(z) + x(y) * z`; on `(A ⊗ A) ⊗ L`, `(x • z)(y) = x * z(y)`. These are the
ring laws only: the scalar condition of an internal Lie–Rinehart algebra is the further equality of
`isLieRinehartAlgebra_iff`.
