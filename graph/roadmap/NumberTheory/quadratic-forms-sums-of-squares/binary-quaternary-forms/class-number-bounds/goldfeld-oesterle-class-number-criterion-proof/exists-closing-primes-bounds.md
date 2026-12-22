# A product bound for the closing constants

There is a constant `C ≥ 0` with the following
property. Let `-d` be a fundamental discriminant, `h = h(-d)` its class number, `m` Oesterlé's
exponent (`oesterleM h`) and `P(d)` the set of primes dividing `d` other than the largest one.
Then `h ≥ 1`, `#P(d) ≤ log₂ h`, `1 ≤ m ≤ √(h/2) + 1`, and for every `P ⊆ P(d)`
`∏_{p ∈ P} (1 - p^{-1/4})^{-2} ≤ C √h`.

This supplies the bound for the product in Oesterlé's `α₆` used for the ratio of the closing
constants: each factor is at most `√2` once `p ≥ (1 - 2^{-1/4})^{-4}`, the finitely many smaller
primes contribute a constant, and `√2^{#P} ≤ √(2h)`. The bound `#P(d) ≤ log₂ h` is genus theory
(`card_primeFactors_sub_one_le_padicValNat_gaussClassNumber`), and `m ≤ √(h/2) + 1` is the
minimality of `m` (recomputed; the source states the estimates without proof).

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, `λ₀` and `c₇(λ)` (p. 319, "Compte tenu du fait que le cardinal de `P(d)` est majoré par la valuation 2-adique de `h`, on vérifie aisément que…").
