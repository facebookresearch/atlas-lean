# Is Lie Rinehart Ring

An internal Lie–Rinehart ring over a commutative ring object `A`: an internal `A`-module `L`
with a bracket `bracket : L ⊗ L ⟶ L` and an anchor `anchor : L ⊗ A ⟶ A`, writing
`⁅x, y⁆ = lift x y ≫ bracket` and `x(a) = lift x a ≫ anchor`, such that for all generalized
elements `x y z : T ⟶ L` and `a b : T ⟶ A`:
the bracket is biadditive, alternating (`⁅x, x⁆ = 0`) and satisfies the Jacobi identity
`⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`; the anchor is biadditive and is a Lie action,
`x(y(a)) = ⁅x, y⁆(a) + y(x(a))`; and `(a • x)(b) = a * x(b)`, `x(a * b) = a * x(b) + x(a) * b`,
`⁅x, a • y⁆ = a • ⁅x, y⁆ + x(a) • y`.
