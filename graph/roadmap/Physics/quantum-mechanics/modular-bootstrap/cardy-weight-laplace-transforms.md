# The Cardy weight and its transforms

For `c ≥ 40`, put `a = (c - 1) / 12`. The Bessel kernel
has Laplace transform `β⁻¹ exp (2π α / β)` with normalization `2π`, and the Cardy density has
transform `β⁻¹ exp (2π a / β) (1 - exp (-2π / β))²`, without another normalization factor. For
`β > 0`, the functions `t ↦ K_α(t) exp (−2πβt)` (for `α ≥ 0`) and `t ↦ ρ_c(t) exp (−2πβt)` are
absolutely integrable on `(0, ∞)`. Their integrals there, multiplied by `2π` for the kernel only,
have the values above. The weight is at least `8π⁴t²` on the nonnegative half-line, vanishes at
zero, and is strictly positive for `t > 0`.

For real or complex test functions, the weighted mass is the nonnegative extended integral of
`‖g(t)‖ V(t)`; when this integrand is integrable, it equals the corresponding real integral.
Half-line integrals use `(0, ∞)`.

Equations (2.11)–(2.13) give the transform formulas and the weight bound. The cited passage does not
prove the extended-integral comparison for real or complex test functions; that is an additional
target here.

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), §2.4, equations (2.11)–(2.13), p. 11, an unrefereed preprint, https://hexagonmath.org/pdf/2611.00174v1#page=11.
