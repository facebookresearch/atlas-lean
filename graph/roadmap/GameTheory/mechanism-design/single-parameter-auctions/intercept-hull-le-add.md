# The raise exceeds `r` by at most the raise of the intercept

Let `r` be concave and
continuous on `[0, 1]` with `r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and
`r(q) = r(a) (1 - q)/(1 - a)` on `[a, 1]`. If `r(0) < c`, then
`interceptHull r c q ≤ r(q) + (c - r(0))` for every `q ∈ [0, 1]`, endpoints included.

The proof shifts the supporting line at `q` (at `q = 0` it uses `interceptHull r c 0 = c`, at
`q = 1` a supporting line on the affine tail).

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 (first bullet), where the intercept is raised by `Δ = c - r(0)`; this bound is a supporting fact of this library.
