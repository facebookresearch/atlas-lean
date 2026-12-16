# Feynman–Kac formula for chord currents

For a valid Schnakenberg network on a finite
nonempty state space, let `Q` be the row-oriented rate matrix with off-diagonal rates `M.W`.
For every initial probability vector `ν`, real chord parameter vector `lam`, and `t ≥ 0`,
the exponential of minus the paired chord current is integrable under `ctmcPathMeasure hQ ν`,
and its expectation is `∑ ω₀, ∑ ω', ν ω₀ * (exp (t L_lam)) ω' ω₀`. The diagonal of `L_lam`
is the original negative exit rate, as in `SchnakenbergNetwork.tilted`.

The discrete measurable space and the explicit nonnegativity and normalization of `ν`
express the finite-state probability law; stationarity of `ν` is not required.

## Sources

- D. Andrieux and P. Gaspard, *Fluctuation theorem for currents and Schnakenberg network theory*, J. Stat. Phys. 127 (2007), 107–131, Section III, equations (40)–(46), https://arxiv.org/abs/cond-mat/0512254; A. Faggionato and D. Di Pietro, *Gallavotti–Cohen-type symmetry related to cycle decompositions for Markov chains and biochemical applications*, J. Stat. Phys. 143 (2011), 11–32, Section 5.1, equations (5.1)–(5.2), https://doi.org/10.1007/s10955-011-0161-7.
