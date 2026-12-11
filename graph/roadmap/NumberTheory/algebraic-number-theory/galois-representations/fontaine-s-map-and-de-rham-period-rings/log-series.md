# Log Series

The logarithm series `log(1 + X) = Σ_{n ≥ 1} (-1)^(n+1) X^n / n` over `W(𝓞_ℂ_[p]♭)[1/p]`, for
a prime `p`: the image of Mathlib's `PowerSeries.log ℚ_[p]` under `ℚ_[p] → W(𝓞_ℂ_[p]♭)[1/p]`.
`PowerSeries.log` needs a `ℚ`-algebra, and `W(𝓞_ℂ_[p]♭)[1/p]` is given only its `ℚ_[p]`-algebra
structure.
