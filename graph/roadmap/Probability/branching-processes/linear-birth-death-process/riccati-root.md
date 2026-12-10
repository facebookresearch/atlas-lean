# Riccati Root

The number `riccatiRoot b d κ = 2 d / (b + d + κ + √((b + d + κ)² - 4 b d))`, for the Riccati
field `riccati b d κ z = b z² - (b + d + κ) z + d` of the linear birth–death process with killing,
with birth rate `b`, death rate `d` and killing rate `κ` per individual. For `b, d, κ ≥ 0` it lies
in `[0, 1]` (`riccatiRoot_nonneg`, `riccatiRoot_le_one`). If moreover `b + d + κ > 0`, it is the
least zero of the field: it is a zero, and the field is positive at every `z < riccatiRoot b d κ`
(`riccati_riccatiRoot`, `riccati_pos_of_lt_riccatiRoot`). For `b > 0` and `d, κ ≥ 0` it is
`(b + d + κ - √((b + d + κ)² - 4 b d)) / (2 b)` (`riccatiRoot_eq_of_pos`).
