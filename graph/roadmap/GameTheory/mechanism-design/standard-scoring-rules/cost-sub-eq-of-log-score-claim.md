# Cost from the log-score claim relation

Let `b ≠ 0`, let `C` be a cost function and let
`P` assign positive prices summing to one to every share vector. If moving the shares from `0` to
`q` earns `b` times the log-score difference of the prices at every outcome,
`q i - (C q - C 0) = b * (log (P q i) - log (P 0 i))`, then exponentiating and normalizing
determine the cost difference and the prices:
`C q - C 0 = b * log ∑ i, P 0 i * exp (q i / b)` and `P q` is the corresponding normalized
exponential family.
