# The killing probability of the linear birth–death process with killing

For a birth rate
`b`, a death rate `d` and a killing rate `κ` per individual and an initial number `n` of
individuals, the probability that the process is ever sent to the cemetery `Δ`: the limit as
`t → ∞` of the mass `1 - ∑ m, p t m` of the cemetery at time `t`, where `p` is the solution of the
forward equations from `n` individuals (`IsForwardSolution b d κ n p`) that `Classical.epsilon`
chooses. As `Δ` is absorbing, that mass is the probability that the process has been killed by
time `t`. For `b, d ≥ 0` and `κ > 0` the limit exists and is `1 - (riccatiRoot b d κ) ^ n`
(`IsForwardSolution.tendsto_one_sub_tsum`, `killingProb_eq`); for `b, d ≥ 0` and `κ = 0` it is
`0` (`killingProb_eq_zero`).
