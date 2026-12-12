# Clock

For a real hazard `r` and budget `e`, take the infimum of the times `v ∈ [s,T]` with
`e ≤ ∫_s^v r(z) dz`. If there are none, return `T+1` (no ring by the horizon). For a
nonnegative integrable hazard on `[s,T]` the cumulative hazard is continuous, so a
nonempty hitting set contains its first time.
