# Moment-generating function of a uniform law on an interval

For `a < b` and `t ≠ 0`, a
real random variable `X` uniform on `[a, b]` has
`mgf X P t = (exp (t * b) - exp (t * a)) / (t * (b - a))`.

## Sources

- derived here from the change of variables `ProbabilityTheory.HasLaw.integral_comp` and the substitution `intervalIntegral.integral_comp_mul_left` in `integral_exp`.
