# The different through the ramification groups

**The different through the ramification groups** (Fontaine–Ouyang, Proposition 1.82, (1.53)
and (1.54)). Let `L / K` be a finite Galois extension with group `G`, in Mathlib's setting of
`differentIdeal`: `A` a discrete valuation ring with fraction field `K`, `B` the integral closure of
`A` in the finite separable extension `L`, a discrete valuation ring and a finite flat `A`-module
with separable residue field extension and local structure map, and `G` a finite Galois group of
`B` over `A` (`IsGaloisGroup G A B`). Then `B` has a generator `x` as an `A`-algebra, and for every
such `x`, with `i_G(s) = v_L(s(x) - x)` (`iG x`), `G_i` and `G_u = G_⌈u⌉` the lower and `G^v` the
upper ramification groups at `𝔪_B`, and `v_L(𝔇_{L/K})` the exponent of `𝔪_B` in the different,

`v_L(𝔇_{L/K}) = ∑_{s ≠ 1} i_G(s) = ∑_{i ≥ 0} (|G_i| - 1) = ∫_{-1}^{∞} (|G_u| - 1) du
  = |G_0| ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`

and `v_K(𝔇_{L/K}) = v_L(𝔇_{L/K}) / e_{L/K} = ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`. The sum over `i ≥ 0` is
written as the sum over `i < N` for any `N` with `G_N = 1` (the later terms vanish), the integrals
are over `(-1, ∞)`, the two integrals of (1.53) are compared with `∑_{s ≠ 1} i_G(s)` read in `ℝ`,
and (1.54) with `v_L(𝔇_{L/K})` read in `ℝ`, divided by `e_{L/K} = (𝔪_B).ramificationIdx A`. The
generator comes from the separability of the residue field extension; the result holds without
assuming `K` complete or its residue field perfect.
