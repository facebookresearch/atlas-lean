# Mixed derivation in multiplier-bound form

`s + ∑ i, a i * q i +
∑ i, g i * f i + ∑ j, h j * (X j ^ 2 - X j) = p - c` where `s ∈ Σ²_d`, the `a i`
are drawn from `P` with sum-of-squares multipliers `q i` satisfying the fixed
multiplier bound, and the equation multipliers `g i` and Boolean equation
multipliers `h j` are arbitrary polynomials with
`(g i * f i).totalDegree ≤ d` and `(h j * (X j ^ 2 - X j)).totalDegree ≤ d`.
See `Cslib.Logic.SoS.MixedDerivation` and the third conjunct of
`sosCertificateModel`.
