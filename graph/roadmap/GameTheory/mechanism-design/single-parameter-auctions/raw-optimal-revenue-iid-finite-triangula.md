# The raw i.i.d. optimum

For `n` buyers (`n = 0` allowed) with independent values, each
with law `μ` satisfying `IsFiniteTriangularLawWith μ v q`, the raw i.i.d. optimum
`BulowKlemperer.rawOptimalRevenue μ n` is `ENNReal.ofReal (v * (1 - (1 - q) ^ n))`.
