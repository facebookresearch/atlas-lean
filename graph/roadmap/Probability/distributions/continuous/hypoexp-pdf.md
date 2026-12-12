# The hypoexponential density as an extended nonnegative real function

The density
`hypoexpPDFReal u n` read in `ℝ≥0∞` through `ENNReal.ofReal`, which sends negative values to `0`;
for nonnegative pairwise distinct rates it takes no negative value
(`ProbabilityTheory.hypoexpPDFReal_nonneg`), so nothing is lost.
