# Split Objective

The vector `(0, …, 0, 1, -1)` of length `k + 2`. Separate facts: it is the objective `c`
of the row player's linear program (with `k = m`) and its right-hand side `b` (with `k = n`),
and its dot product with a vector `(w, r, s)` is `r - s` (`splitObjective_dotProduct`).
