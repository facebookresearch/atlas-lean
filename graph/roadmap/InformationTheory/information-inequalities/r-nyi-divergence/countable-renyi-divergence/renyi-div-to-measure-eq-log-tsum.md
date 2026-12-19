# Rényi divergence as the logarithm of an atomic sum

Let `p, q` be PMFs on a
measurable space `X` with measurable singletons, and let `α` be real with `1 < α`. In `EReal`,
`renyiDiv p.toMeasure q.toMeasure α = (α - 1)⁻¹ * ENNReal.log (∑' x, p x * (p x / q x) ^ (α - 1))`,
with the sum over all `x : X`, the reciprocal taken in `ℝ`, and the natural logarithm extended
to zero and infinity. No summability or support inclusion is assumed.

## Sources

- Mironov, §III, Definition 3, for the natural-log normalization; the extended PMF sum is derived here with the conventions of van Erven–Harremoës, §II.A, Definition 2.
