# Is Hydrostatic Star

A Newtonian hydrostatic sphere of radius `R` with the ultra-relativistic degenerate
equation of state `P = K ρ^(4/3)`. The density is continuous on `[0, R]`, positive on
`[0, R)` (center and interior) and zero at the surface; the pressure is differentiable on
the open interior `(0, R)` with `P' = -G m ρ / r²` there, where `m` is
`PhyslibExt.Astrophysics.WhiteDwarf.mass`. No regularity of `P` at the center or at the
surface is required; `IsHydrostaticStar.of_contDiffOn` accepts the `C¹` form.
