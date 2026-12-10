# At most one split prime below `U`

Let `D` be a fundamental imaginary quadratic
discriminant with `|D| > 4`, let `h = h(D)` be its class number, `U = (√|D|/2)^{1/m}` Oesterlé's
parameter (`oesterleU`), `b_n` the coefficients of the reduced-forms series
`B(s) = ∑_{q ∈ Q^{réd}} (a(q)^{-s} + ∑_{(m, k), k ≥ 1, (m, k) = 1} q(m, k)^{-s})`
(`reducedFormsCoeffs`) and `ν_n` the coefficients of `ζ_K(s)/ζ(2s) = ∑ |μ(n)| n^{-s} · L(χ_D, s)`
(`AbsMoebiusKronecker.nu`). Assume `b_n = ν_n` for `n ≤ √|D|/2` (Oesterlé's (1.3.2)). Then there
is at most one prime `p ≤ U` with `χ_D(p) = 1`.

If `p ≠ q` were two such primes, the numbers `p^a q^b` with `a + b ≤ m' = ⌊m⌋` are distinct, at
most `U^{m'} ≤ √|D|/2`, and `ν_{p^a q^b} = ν_{p^a} ν_{q^b}` with `ν_{p^a} = 2` for `a ≥ 1`; so
`∑_{n ≤ √|D|/2} ν_n ≥ 2m'² + 2m' + 1 > h`, contradicting `∑_{n ≤ √|D|/2} b_n ≤ h`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, Lemme 1, part 1 (p. 318), using §1.4 b) (p. 312).
