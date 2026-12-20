# The real gamma measure with shape and rate parameters

For real shape $a$ and rate $r$, the gamma measure is Lebesgue measure weighted by the extended nonnegative density obtained from the real function $r^a x^{a-1}e^{-rx}/\Gamma(a)$ on $x≥0$, and zero on $x<0$. For a negative rate, Mathlib uses the real power $r^a=|r|^a\cos(\pi a)$. For a zero base it uses $0^y=0$ for every nonzero real exponent $y$, including negative exponents, and $0^0=1$. At $a=0,-1,-2,\ldots$, Mathlib sets $\Gamma(a)=0$; division by a zero denominator gives zero. Negative real density values are converted to zero. The measure is defined for all real parameters; positive shape and rate are the usual probability-law case.

Source: Mathlib, [`ProbabilityTheory.gammaMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gamma.lean#L127 "ProbabilityTheory.gammaMeasure").
