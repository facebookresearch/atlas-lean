# The virtual quantile maximizes `r(q) - y q`, at every real threshold

For a continuous
concave `r` on `[0, 1]` and any real `y`, `q_y = virtualQuantile r y` satisfies
`r x - y x ≤ r q_y - y q_y` for every `x ∈ [0, 1]`. Continuity on `[0, 1]` matters at the ends:
a concave curve that jumps down at `0` can fail this when `q_y = 0`.
