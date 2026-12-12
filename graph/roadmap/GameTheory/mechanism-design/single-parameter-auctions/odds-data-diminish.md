# `OddsData` for the DIMINISH-transformed odds

Given `r` concave and continuous on `[0,
1]` with `r(0) = 0`, `0 < v < U`, `lam > 0`, `D ≥ 0`, `exp (-D) * lam - (1 - exp (-D)) > 0`,
`(valueLaw r).real (Iio p) < 1` on `(0, U)`, linear segment `odds r p = p / lam` on `(0, v]`,
and positive denominator `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, the
transformed function `p ↦ topOdds (1 - exp (-D)) (exp (-D)) p (odds r p)` satisfies `OddsData
U`.
