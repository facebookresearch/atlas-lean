# Box-to-local-density approximation

**Box-to-local-density approximation** (Conlon–Fox–Zhao, p. 20, Eq. (28) to (29)).
The proportion of points of an integer box `∏ r, [a r, a r + S r)` at which every
`d k` divides the corresponding `W`-tricked form differs from the local density by at most
`∑ r, D / S r`, where `D = lcm_k d k` is the period of the divisibility conditions.

The box sides must be positive (`∀ r, 1 ≤ S r`) and the divisors positive (`∀ k, 1 ≤ d k`), so
that `D ≥ 1`. Without the second hypothesis the statement would be false in general:
`localDensity` returns `0` by convention when `lcm d = 0`.
