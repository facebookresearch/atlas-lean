# Mixed minmax payoff

**Mixed minmax payoff** of player `i`: the infimum, over profiles `σ` in which the other
players mix independently, of player `i`'s best-response value,
`min_{σ₋ᵢ} max_{aᵢ} U_i(aᵢ, σ₋ᵢ)`. The entry `σ i` does not matter (`bestResponseValue_update`)
and the infimum is attained (`exists_minmaxProfile`). This is the minimax value `v_i*` of
Fudenberg and Maskin (1986, §2, p. 536); it excludes correlated punishments.
