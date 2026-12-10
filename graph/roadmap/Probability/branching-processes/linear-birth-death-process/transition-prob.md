# Transition probabilities of the linear birth–death process

`transitionProb b d t x y`
is `p(x → y, t)`, the probability that a linear birth–death population with per-capita birth
rate `b` and death rate `d` has `y` individuals at time `t` when it has `x` individuals at time
`0`. The families of the `x` founders evolve independently, each with Kendall's law
`MathlibExt.Probability.LinearBirthDeath.prob b d t` from one individual, so `p(x → ·, t)` is the
`x`-fold convolution of that law: `p(0 → y, t)` is `1` for `y = 0` and `0` otherwise, and
`p(x + 1 → y, t) = ∑_{i + j = y} p(1 → i, t) p(x → j, t)`. Meaningful for `0 ≤ b`, `0 ≤ d`,
`0 ≤ t` (`hasSum_transitionProb`).

## Sources

- A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theoretical framework (`p(a → n, t)`, Eq. (1)); D. G. Kendall (1948).
