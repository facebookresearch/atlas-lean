# Log-mass in dispersion form

For `ϕ > 0`, `ν ≥ 0` and `y = 0` whenever `ν = 0`,
`Real.log NB(y; 1/ϕ, ν) = log Γ(y + 1/ϕ) - log Γ(1/ϕ) - log y! - (y + 1/ϕ) log(1 + ν ϕ) +`
`y log ϕ + y log ν`. At `ν = y = 0` both sides are `0`, the last term by `y = 0`. The excluded
case `ν = 0 < y` has mass `0`, whose `Real.log` is `0` by Lean's convention, not `-∞`.
