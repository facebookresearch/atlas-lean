# Exact law of threshold excesses

For a real CDF `F` and a threshold `u` with
`F u < 1`, the CDF of the excess
`X - u` conditional on `X > u` is zero for `y < 0` and equals
`(F (u + y) - F u) / (1 - F u)` for `y ≥ 0`. Here `X` is the identity random
variable on `ℝ` with law `F.measure`; conditional event masses are converted to `ℝ`
using `ENNReal.toReal`.

Definition 5.13 displays the quotient for `0 ≤ y < x_F − u`, where `x_F` is the
right endpoint. This statement gives the CDF on all of `ℝ`, including zero below
zero and one at or above a finite upper endpoint.

[source]: https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24

## Sources

- QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.13 ([exact excess law][source]).
