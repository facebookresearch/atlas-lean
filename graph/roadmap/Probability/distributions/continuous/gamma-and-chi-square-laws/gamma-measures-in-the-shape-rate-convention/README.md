# Gamma measures in the shape–rate convention

For real shape $a$ and rate $r$, the gamma measure is Lebesgue measure weighted by the extended nonnegative density obtained from the real function $r^a x^{a-1}e^{-rx}/\Gamma(a)$ on $x≥0$, and zero on $x<0$. Mathlib uses real powers and total real division: if $Γ(a)=0$, division by that denominator gives zero. Negative real density values are converted to zero. The measure is defined for all real parameters; positive shape and rate are the usual probability-law case.

## Idea

The second parameter is a rate, not a scale: it multiplies the observation in the exponential. This distinction matters when comparing parameterizations with reciprocal second parameters.

## Statements

- [The real gamma measure with shape and rate parameters](the-real-gamma-measure-with-shape-and-rate-param.md) (`ProbabilityTheory.gammaMeasure`)
