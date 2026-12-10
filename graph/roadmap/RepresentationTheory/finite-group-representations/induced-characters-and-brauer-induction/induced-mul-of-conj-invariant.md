# Projection formula for induction

For a field `K` in which the order of `H` is
invertible (the instance argument `[NeZero (Nat.card H : K)]`), if `f : G → K` is a class
function, that is, `f (x⁻¹ * g * x) = f g` for all `x g : G`, then
`induced H φ g * f g = induced H (fun y => φ y * f y) g` for every `g : G`.
