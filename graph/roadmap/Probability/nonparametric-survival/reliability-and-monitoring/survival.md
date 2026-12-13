# Survival

`survival h τ t = exp (-∫ s in τ..t, h s)`. For `τ ≤ t` and a nonnegative,
locally integrable rate on `[τ,∞)`, this is the probability of no event by `t`. For `t < τ`
it is `exp (∫ s in t..τ, h s)`, greater than one exactly when that integral is positive;
it is not a probability there. The real interval integral is zero when not integrable.
