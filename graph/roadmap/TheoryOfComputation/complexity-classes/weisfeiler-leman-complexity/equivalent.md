# Weisfeiler–Leman equivalence

For `k = 1`, graphs `G` and `H` are equivalent when, at
every round `s`, their multisets of 1-dimensional colors from uniform initial colors agree
(`wlColors` with the initial coloring `fun _ => ()`). For every other `k`, `0` included, they
are equivalent when their `k`-tuple histograms agree at every round.
