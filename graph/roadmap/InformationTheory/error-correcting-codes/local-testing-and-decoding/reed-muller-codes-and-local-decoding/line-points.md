# Points of the line through two points

`linePoints m x z = univ.image (AffineMap.lineMap x z)` is the set of points
`AffineMap.lineMap x z t = x + t • (z - x)` for all `t : F`. It is the line through `x` and
`z` when `x ≠ z`, and the singleton `{x}` when `x = z`.
