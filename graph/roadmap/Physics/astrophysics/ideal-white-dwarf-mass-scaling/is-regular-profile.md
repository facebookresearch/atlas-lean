# Is Regular Profile

A regular normalized index-three Lane–Emden profile `θ` on `[0, z]`, where `z` is the
first zero. In full:
- `0 < z`, and `θ` is differentiable on the closed interval `[0, z]` (one-sided at the
  ends);
- `θ(0) = 1`, `θ > 0` on `[0, z)` and `θ(z) = 0`;
- the slope `θ'`, taken as the derivative within `[0, z]`, vanishes at the center;
- the flux `-x² θ'(x)` is continuous on `[0, z]`; at the surface `θ'(z)` is the derivative
  from inside the star (regular surface flux);
- on `(0, z)` the flux has derivative `x² θ(x)³`, i.e. `(x² θ')' = -x² θ³`, the
  index-three Lane–Emden equation.
The mass is never defined as a boundary derivative: `IsRegularProfile.massIntegral` proves
that the integrated density is the flux.
