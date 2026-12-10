# The expected size given survival (Eq. (2))

`Ñ(t) = x e^{(b-d)t} / (1 - p(x → 0, t))`,
which for `0 ≤ b`, `0 ≤ d`, `0 ≤ t` is the expected size at time `t` of a linear birth–death
population started from `x` individuals, conditioned on survival to time `t`
(`hasSum_mul_transitionProb_div`). It is `0` for `x = 0`.

## Sources

- A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (2).
