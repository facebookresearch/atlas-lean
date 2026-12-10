# Rate Measure

The **jump rates of the two-type logistic branching process with mutation** with offspring
rate measures `μp`, `μm` on `ℕ`, competition parameter `m`, mutation parameters `θp`, `θm` and
carrying capacity `K`, from the state `x = (n₊, n₋)` of numbers of individuals of types `+` and
`-`: the measure on `ℕ × ℕ` that is the sum of
* `n₊ μp {i}` at `(n₊ - 1 + i, n₋)` and `n₋ μm {i}` at `(n₊, n₋ - 1 + i)`, for every `i`
  (an individual replaced by `i` children; `i = 1` leaves the numbers unchanged);
* `n₊ (n₊ + n₋) m / K` at `(n₊ - 1, n₋)` and `n₋ (n₊ + n₋) m / K` at `(n₊, n₋ - 1)` (deaths from
  competition);
* `n₊ θp / K` at `(n₊ - 1, n₋ + 1)` and `n₋ θm / K` at `(n₊ + 1, n₋ - 1)` (changes of type),

with truncated subtraction on `ℕ` and `m / 0 = θp / 0 = θm / 0 = 0`.
