# Extended Inversion

On `OnePoint E`, this map exchanges `a` with the point at infinity and sends each other finite
point `x` to `EuclideanGeometry.inversion a r x` (which is `a` when `r = 0`). For a nonzero real
$r$, it is inversion in the sphere with centre $a$ and radius $\lvert r\rvert$.
For `0 < r` it is an involution (`extendedInversion_involutive`), hence a permutation
(`Function.Involutive.bijective`).
