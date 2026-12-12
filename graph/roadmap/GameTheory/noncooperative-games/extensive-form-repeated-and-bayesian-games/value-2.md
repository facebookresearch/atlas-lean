# Value

Player `i`'s expected normalized discounted payoff of the infinite game from the history `h`,
before the current lottery is drawn. The definition uses `limUnder` for every real `δ`; for
`0 ≤ δ < 1` it is the limit of the finite-horizon expectations (`tendsto_horizonValue`).
