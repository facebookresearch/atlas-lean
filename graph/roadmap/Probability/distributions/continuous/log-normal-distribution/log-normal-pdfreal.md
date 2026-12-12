# The log-normal density

**The log-normal density** with log-mean `μ` and log-variance `v`: for `x > 0` the Gaussian
density of `log x` divided by `x` (the Jacobian of `x ↦ log x`),
`exp (-(log x - μ)² / (2 v)) / (x √(2 π v))`; it is `0` for `x ≤ 0`, and identically `0` when
`v = 0`, where the law is a Dirac mass (`logNormalMeasure_zero_var`).
