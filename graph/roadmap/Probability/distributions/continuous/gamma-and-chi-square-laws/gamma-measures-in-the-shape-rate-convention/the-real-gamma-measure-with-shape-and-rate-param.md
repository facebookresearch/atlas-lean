# The real gamma measure with shape and rate parameters

For real shape $a$ and rate $r$, the gamma measure is Lebesgue measure weighted by the extended nonnegative density obtained from the real function $r^a x^{a-1}e^{-rx}/\Gamma(a)$ on $x≥0$, and zero on $x<0$. Mathlib uses real powers and total real division: if $Γ(a)=0$, division by that denominator gives zero. Negative real density values are converted to zero. The measure is defined for all real parameters; positive shape and rate are the usual probability-law case.

Source: Mathlib, [`ProbabilityTheory.gammaMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gamma.lean#L127 "ProbabilityTheory.gammaMeasure").
