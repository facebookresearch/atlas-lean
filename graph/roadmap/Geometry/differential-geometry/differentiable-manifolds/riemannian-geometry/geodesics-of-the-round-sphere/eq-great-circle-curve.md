# Curves with radial acceleration on a sphere parametrise great circles

Let `γ` be a
`C²` curve on the sphere of radius `R` about the origin whose acceleration is always a
multiple of its position, with `γ' 0 ≠ 0`. These assumptions force `R > 0`. Then
`γ = greatCircleCurve (γ 0) w a` for `a = ‖γ' 0‖ / R > 0` and
`w = (R / ‖γ' 0‖) • γ' 0`, which has norm `R` and is orthogonal to
`γ 0`. With `MathlibExt.Geometry.SphereGreatCircles.greatCircleCurve_spec` this says that such
curves are exactly the curves `greatCircleCurve p w a` with `a ≠ 0` and `p`, `w` orthogonal of
norm `R`.
