# A sequence whose increments form a valley crosses the chord at most once, downwards

Let
`π : ℕ → ℝ` with `π 0 = 0` whose increments `s k = π (k + 1) - π k` first do not increase and
then do not decrease: `IsUnimodal (fun k => -s k) (N - 1)`. If `N π j ≤ j π N` at an index
`1 ≤ j`, then `N π k ≤ k π N` at every index `j ≤ k < N`: once the sequence is at or below the
chord through `(0, 0)` and `(N, π N)`, it stays there up to the index `N - 1`.

## Sources

- derived here.
