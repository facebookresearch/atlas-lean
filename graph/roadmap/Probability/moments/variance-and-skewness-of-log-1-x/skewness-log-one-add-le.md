# `log (1 + X)` does not increase the skewness

For a random variable `X ≥ 0` in `L³` on a
probability space, the skewness of `log (1 + X)` is at most that of `X`; both are `0` when the
variance of `X` is `0`. Equality can hold, as for every two-point distribution;
`skewness_log_one_add_lt` gives strict inequality for every `X` that does not take at most two
values almost surely. Van Zwet (1964), Theorem 2.2.1, shows that a convex, non-decreasing,
non-constant transformation does not decrease the standardized odd central moments; this is its
third-moment case for the convex increasing `φ y = exp y - 1`, as `X = φ (log (1 + X))`.
