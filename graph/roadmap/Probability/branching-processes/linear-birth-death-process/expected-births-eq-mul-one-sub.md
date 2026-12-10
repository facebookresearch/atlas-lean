# The expected number of births against `b x e^{(b-d)T} / (b - d)`

For `0 ≤ b`, `0 ≤ d`,
`0 ≤ T`, `b ≠ d` and `x` individuals at time `0`,
`B(T) = (b x e^{(b-d)T} / (b - d)) (1 - e^{-(b-d)T})`. When `d < b`, `0 < e^{-(b-d)T} ≤ 1`, so
`B(T)` is the count `b x e^{(b-d)T} / (b - d)` less the fraction `e^{-(b-d)T}` of it, and that
count is the large-time form of `B(T)` (`tendsto_expectedBirths_div`).
