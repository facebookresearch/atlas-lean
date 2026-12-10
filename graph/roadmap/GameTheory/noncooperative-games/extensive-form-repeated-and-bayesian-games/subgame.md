# Subgame

The subgame of the `N`-round repetition after the history `h`, in strategic form: strategies
are full repeated-game strategies, and the payoff of a profile is the cumulative payoff of the
whole play following `h`, the past payoff of `h` plus the continuation payoff of the
`N - h.length` remaining rounds. The root game is `subgame G N []`.
