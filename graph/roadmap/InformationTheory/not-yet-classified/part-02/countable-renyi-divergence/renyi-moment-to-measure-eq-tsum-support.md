# Rényi moment on the reference support

Let `p, q` be PMFs on a measurable space
`X` with measurable singletons, let `α` be real with `1 < α`, and assume `p.support ⊆ q.support`.
Then `renyiMoment p.toMeasure q.toMeasure α = ∑' x : q.support, p x ^ α / q x ^ (α - 1)`
in `ℝ≥0∞`. Only points of positive reference mass are summed.

## Sources

- van Erven–Harremoës, §II.A, discussion after Remark 1, (11)–(12), for the support caveat; the equality for PMFs under support inclusion is derived here.
