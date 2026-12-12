# The probability that the linear birth–death process with killing is ever killed

Let the
birth and death rates `b`, `d` be nonnegative and the killing rate `κ` positive, and let `p` solve
the forward equations from `n` individuals (`IsForwardSolution b d κ n p`). Then the mass
`1 - ∑ m, p t m` of the cemetery at time `t` tends to `1 - a ^ n` as `t → ∞`, where
`a = riccatiRoot b d κ` is the least zero of the Riccati field (`riccati_riccatiRoot`,
`riccati_pos_of_lt_riccatiRoot`).
