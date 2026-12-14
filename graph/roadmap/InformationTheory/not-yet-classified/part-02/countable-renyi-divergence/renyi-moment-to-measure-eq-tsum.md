# Rényi moment as a sum over the whole space

Let `p, q` be PMFs on a measurable
space `X` with measurable singletons. For real `1 < α`, in `ℝ≥0∞`,
`renyiMoment p.toMeasure q.toMeasure α = ∑' x, p x * (p x / q x) ^ (α - 1)` over all `x : X`.
A point with `p x ≠ 0` and `q x = 0` contributes infinity; a point with `p x = 0` contributes
zero. Neither countability of `X` nor support inclusion is required.

## Sources

- Rényi, §3, (3.3), for finite positive-reference sums; van Erven–Harremoës, §II.A, Definition 2, for extended values. The PMF identity in this form is derived here.
