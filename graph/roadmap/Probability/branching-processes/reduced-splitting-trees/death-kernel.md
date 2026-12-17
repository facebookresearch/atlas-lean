# Death Kernel

For a branch born at calendar time `b`, with death rate `μ(u,x)` at time `u` and age `x`,
put `S(b,v) = exp(−∫_b^v μ(u,u−b) du)` and `g(b,v) = μ(v,v−b) · S(b,v)`. The expression
is defined for all real `b,v`, without a horizon parameter. For `v ≥ b` and a nonnegative
integrable hazard along the cohort from `b` to `v`, `S` is its survival factor and `g` its
death-time density. No density interpretation is asserted for `v < b`.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, p. 5, equation (2) (cohort death-time density).
